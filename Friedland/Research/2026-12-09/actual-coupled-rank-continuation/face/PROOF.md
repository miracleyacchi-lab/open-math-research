# Actual relation spaces for moving-face completion

2026-12-09 JST. All spaces are complex. This extends the
[previous moving-face theorem](../../../2026-12-08/shared-factor-first-order-completion/face/PROOF.md).
It removes the unnecessary old-fullness hypothesis from the exact rank
identity, replaces the right-inverse expression by an intrinsic actual
relation space, and distinguishes a sufficient stationary-subsystem
criterion from the coupled problem. It also proves an obstruction to
putting several new points on one added factor line.
No uniform completion or full Friedland proof is claimed.

## 1. Actual factors and the exact identity without an old full seed

Let the old spaces have dimensions A,B,C. Adjoin a second-factor
space F of dimension h. Fix r old nonzero full points
(x_i,y_i,z_i), with y_i in the old second space, and K new nonzero
full points (u_j,v_j,w_j), with v_j in F. Move only the old second
factors:

\[
y_i(\tau)=y_i+\tau f_i,\qquad f_i\in F.
\tag{1}
\]

All three arms of every label retain these same actual factors.
No old fullness assumption is made in this section.

As in the retained proof, the literal Jacobian has the block form

\[
J_\tau=
\begin{pmatrix}
J_{\rm old}&0&N\\
\tau C_f&Q&0
\end{pmatrix}.
\tag{2}
\]

Combine its first and third column blocks:
\(A_0=[J_{\rm old},N]\), \(C_0=[C_f,0]\). In this order,

\[
J_\tau=
\begin{pmatrix}A_0&0\\ \tau C_0&Q\end{pmatrix}.
\tag{3}
\]

Pivot only the image of A_0. A constant column basis consists of its
independent pivot lifts and a basis Z of ker A_0. After eliminating
the lower entries under the pivots, the remaining lower matrix is
\([Q,\tau C_0Z]\). Rows in the old space outside im A_0 are zero.
Consequently, for every nonzero tau,

\[
\operatorname{rank}J_\tau
=\operatorname{rank}A_0+
\operatorname{rank}[Q,C_0Z]
=\operatorname{rank}J_0+\operatorname{rank}\kappa_f,
\tag{4}
\]

where \(\kappa_f=\pi J_1|_{\ker J_0}\). This proof uses no full-rank
hypothesis on A_0 or J_old. The image of kappa lies in the added-space
part of the cokernel; it cannot repair the old-space deficit
\(ABC-\operatorname{rank}A_0\).

Thus a possible starting seed is the mixed old system consisting of
r old full points and the K new old-second-direction arms. Fullness
of that mixed system is sufficient as the old-space hypothesis.
Its existence in every desired format is not asserted.

## 2. A right-inverse-free quotient by all actual radial products

Put \(S=\mathbb C^A\otimes\mathbb C^C\), and let

\[
R=\operatorname{span}\{x_i\otimes z_i,\ u_j\otimes w_j\}
\subset S,\qquad U=S/R,\quad s=\dim R.
\tag{5}
\]

It is essential to include the new products in R. Their old-second
arms are exactly the N columns in (2). Omitting them would discard
the relations previously represented by \(-C_f R_{\rm old}N\).

Define actual matrix-tangent images in U:

\[
V_i=\operatorname{im}(\mathbb C^A\otimes z_i+x_i\otimes\mathbb C^C),
\quad
W_j=\operatorname{im}(\mathbb C^A\otimes w_j+u_j\otimes\mathbb C^C).
\tag{6}
\]

For nonzero factors, \(\dim V_i,\dim W_j\le L:=A+C-2\), because
their radial lines already lie in R. Let

\[
\mathcal D=\bigoplus_{i=1}^r V_i,\qquad
T_Y((a_i)_i)=\sum_i y_i\otimes a_i,\qquad
T_H((a_i)_i)=\sum_i f_i\otimes a_i,
\tag{7}
\]
\[
\mathcal N=\sum_{j=1}^K v_j\otimes W_j\subset F\otimes U,
\qquad
\Psi_H:\ker T_Y\longrightarrow(F\otimes U)/\mathcal N,\quad
\Psi_H=[T_H].
\tag{8}
\]

Every factor and every subspace in these expressions belongs to the
same actual tuple.

**Theorem 1.** For every nonzero tau,

\[
\boxed{
\operatorname{rank}J_\tau
=(B+h)s+\operatorname{rank}T_Y+\dim\mathcal N
+\operatorname{rank}\Psi_H.
}
\tag{9}
\]

Equivalently, putting
\(\delta_{\rm old}=B\dim U-\operatorname{rank}T_Y\) and
\(\delta_{\rm new}=h\dim U-\dim\mathcal N\),

\[
\boxed{
\operatorname{corank}J_\tau
=\delta_{\rm old}+\delta_{\rm new}
-\operatorname{rank}\Psi_H.
}
\tag{10}
\]

In particular, full span is equivalent to T_Y being onto and Psi_H
being onto. The latter criterion alone suffices when an old full seed
is available, or when the weaker mixed old seed in Section 1 is full.

**Proof.** All second-direction arms, old and new, span
\((\mathbb C^B\oplus F)\otimes R\), which is independent of tau.
After quotienting by this space, the remaining tangent span is

\[
\{(T_Y a,\tau T_H a):a\in\mathcal D\}
+(0,\mathcal N).
\tag{11}
\]

Project (11) onto the old component. Its image is im T_Y, and its
kernel in the added component is
\(\tau T_H(\ker T_Y)+\mathcal N\). Taking dimensions proves (9).
At zero the quotient span is im T_Y direct-sum N, so comparison with
(4) gives \(\operatorname{rank}\Psi_H=\operatorname{rank}\kappa_f\).

This also directly identifies the first-order image. Relations in
ker T_Y lift to original column relations by compensating their
radial products with the old and new second arms. Conversely, any
original relation projects to ker T_Y. A local lift that vanishes
in U has derivative in \(F\otimes R\), already quotiented out.
No formal independent quotient entries have been introduced. QED.

### Exact dual criterion

A functional \(q\in(F\otimes U)^*\) annihilating N belongs to the
dual kernel of Psi_H precisely when there exists
\(E\in(\mathbb C^B\otimes U)^*\) such that

\[
E(y_i,a)=q(f_i,a)\quad
\text{for every }i\text{ and }a\in V_i.
\tag{12}
\]

Indeed the functional \((q(f_i,-)|_{V_i})_i\) must annihilate
ker T_Y, which is equivalent to belonging to im \(T_Y^*\).
If T_Y is onto, E is unique. In that case completion is equivalent
to the only q satisfying (12) and \(q(v_j,W_j)=0\) being zero.

The common-shear invariance is transparent here:
replacing H by \(H-\phi Y\) changes \(T_H\) by
\((\phi\otimes1)T_Y\), hence does not change Psi_H on ker T_Y.

## 3. When the pure-new-factor placement is generically unrestricted

Assume K<=h. Let X be the unrestricted actual factor space for
r+K points in dimensions (A,B+h,C), and let P be the parameter
space of (1) at tau=1, with the last K second factors in F.

The map \(GL(B+h)\times P\to X\) is dominant. In fact, a generic
tuple of K second vectors is independent, and an invertible linear
map puts their span inside the fixed h-space F. The old second
vectors are unrestricted after the sum \(y_i+f_i\).

Suppose the condition that T_Y is onto is nonempty in P.
It is a polynomial rank open: equivalently [J_old,N] is onto.
It is nonempty in particular if an old full r-point seed exists.
P is irreducible, so this open intersects the maximal-Jacobian-rank
open in P. The latter has the same rank as the unrestricted generic
rank in X, by dominance and invariance under GL(B+h).

**Theorem 2.** Under these hypotheses, restricting to pure-F new
points and a full mixed old projection does not lower the generic
Jacobian rank. If the unrestricted generic tangent corank is e,
and the generic frozen added deficit is delta_new, then

\[
\boxed{
\operatorname{rank}_{\rm gen}\Psi_H
=\delta_{\rm new}-e.
}
\tag{13}
\]

Take the simultaneous generic rank open for the frozen Q block to
obtain this formula from (9). It concerns generic ranks on that open;
a special drop in rank Q can change the size of kappa and is not
being counted as an increase in generic completion.

Thus, when K<=h and the mixed seed is available, proving Psi_H
onto is exactly as strong as proving the target full Jacobian exists.
The assertion has no extra general-position compatibility hypothesis.
It also does not supply the missing full-rank minor. When K>h,
the pure-F condition is a genuine restriction, as Section 5 shows.

## 4. A sufficient stationary-subsystem criterion, and its exact limit

Let I be the moving labels, let m=|I|, and set f_i=0 outside I.
Write

\[
\mathcal R_J=\sum_{i\notin I} y_i\otimes V_i
\subset\mathbb C^B\otimes U.
\]

The projection of ker T_Y onto \(\bigoplus_{i\in I}V_i\) is exactly
the kernel of the map
\[
\bigoplus_{i\in I}V_i\longrightarrow
(\mathbb C^B\otimes U)/\mathcal R_J.
\tag{14}
\]
Indeed, the moving contribution can be completed to a relation
precisely when its old component belongs to R_J.

If the stationary subsystem already spans, i.e.
\(\mathcal R_J=\mathbb C^B\otimes U\), every moving tuple lifts.
Theorem 1 then becomes the explicit equality

\[
\boxed{
\operatorname{im}\Psi_H
=\left(\mathcal N+\sum_{i\in I}f_i\otimes V_i\right)/\mathcal N.
}
\tag{15}
\]

This hypothesis is the fullness of the old mixed system consisting
of r-m full stationary labels and the second-direction arms of
the other m old labels and all K new labels. The new radial products
are included. It is weaker than asking the r-m stationary full
points by themselves to span the old ambient space.

### Conditional exact pair promotion for h=2

Suppose the stationary condition is a nonempty open in the actual
parameters and \(h=2\), \(A\le C\). After (15), the added quotient
is precisely the actual pair system with K+m full labels and r-m
external first-arm labels. Its generic conormal is therefore the
retained
[exact pair formula](../../../2026-12-07/exact-pair-rectangular/PROOF.md)
at those counts.

In the range \(2\le K+m\le A\), put \(H=AC-r-K\). The exact
generic enlarged corank is

\[
\boxed{[\,2H-(K+m)(A+C-2)\,]_+.}
\tag{16}
\]

The proof of simultaneous genericity is necessary: the stationary
open involves the old second factors and all actual radial products.
The pair minor involves the same long factors and the moving/new
F-components. Each is a nonzero polynomial on the common irreducible
parameter space when the stated stationary open is nonempty. Their
product is nonzero. This does not prove that stationary open is
nonempty for every set of dimensions and counts.

### Perfect-budget obstruction to the stationary shortcut

Assume the total r+K radial products are independent, and write
\(H=AC-r-K\), \(L=A+C-2\),
\[
\sigma=r(B+L)-ABC,\qquad
\sigma'=(r+K)(B+h+L)-A(B+h)C.
\]

The stationary condition requires
\[
(r-m)L\ge BH,\qquad
mL\le rL-BH=\sigma+KB.
\tag{17}
\]

Each new \(W_j\) has dimension at most L, so
\(\dim\mathcal N\le KL\) and
\[
\delta_{\rm new}\ge hH-KL=\sigma+KB-\sigma'.
\tag{18}
\]
Completion by (15) needs \(mL\ge\delta_{\rm new}\).

If the target is perfect, \(\sigma'=0\), (17)--(18) force
\[
\boxed{mL=\sigma+KB,\qquad L\mid(\sigma+KB).}
\tag{19}
\]
They also force every capacity inequality used above to be an
equality. Thus this sufficient shortcut cannot repair a nonintegral
moving-label budget at a perfect target.

For the retained (6,8,6;r16,h2,K2) example, L=10 and
sigma+KB=16, so the successful two-label motion cannot satisfy the
stationary condition. The (4,4,4;r7,h2,K1) example has L=6 and
sigma+KB=10 and has the same limitation. For
(5,6,5;r11,h2,K2), L=8, sigma+KB=16 and sigma'=8; one-label
stationary completion is not ruled out. The coupled relations of
Theorem 1 remain necessary outside the shortcut.

## 5. Dependencies intrinsic to the new subspace cannot be repaired

Let \(g_h(A,C;K)\) denote the maximum tangent span dimension of
K actual full points in \(\mathbb C^A\otimes F\otimes\mathbb C^C\).
This is a definition, not an assumption of expected rank.
The tangent span of the K new points in the enlarged whole space
has generic dimension exactly
\[
B\min(K,AC)+g_h(A,C;K).
\tag{20}
\]
The two summands lie in different old/added second-factor components.
Their individual maximal-rank opens intersect on the same actual
factor space. Consequently every configuration, with old points
moving arbitrarily or remaining fixed, satisfies
\[
\boxed{
\operatorname{rank}J
\le r(A+B+C+h-2)+B\min(K,AC)+g_h(A,C;K).
}
\tag{21}
\]

For K<=AC define the new-group redundancy
\[
\Delta_h=K(A+C+h-2)-g_h(A,C;K)\ge0.
\]
This counts relations within the new-point tangents. It includes
ordinary saturation relations and is not being called a secant
defect. Equation (21) implies the necessary condition
\[
\boxed{\sigma'\ge\Delta_h}
\tag{22}
\]
for full span at r+K points. Old velocities cannot remove relations
supported entirely on the new labels.

### One added line

For h=1 and K<=min(A,C), the new local system is a matrix tangent
system. The new first and third spans have dimensions K generically,
and its tangent sum is
\[
\mathbb C^A\otimes Z+X\otimes\mathbb C^C.
\]
Its dimension is \(K(A+C-K)\). Thus
\[
\boxed{\Delta_1=K(K-1).}
\tag{23}
\]
In particular, a perfect target cannot be completed by this pure-line
placement when K>=2, even if all old factors may move freely.

This excludes an unbounded family of proposed optimal one-step
extensions. For every integer a>=6, take
\[
(A,B+h,C)=(a,2a-1,3a),\quad h=1,\quad r'=a^2.
\]
The target is ordered and critical, since
\(3a\le2(a-1)^2\), and it is perfect:
\(A(B+1)C=a^2(A+B+C-1)\).
The expected old count at B=2a-2 is
\[
r=\left\lceil\frac{3a^2(2a-2)}{6a-4}\right\rceil
=a^2-\left\lfloor\frac{a^2}{3a-2}\right\rfloor.
\]
Hence the proposed new count is
\[
K=\left\lfloor\frac{a^2}{3a-2}\right\rfloor,\qquad 2\le K<a.
\]
Equation (23) leaves corank at least K(K-1)>0 at the optimal
r'=a^2 point budget. This holds whether or not the desired old
full seed exists. It is an obstruction to the pure-new-line
placement, not a counterexample to the tensor conjecture.

### Two added directions

For h=2 and 2<=A<=C, the retained exact pair theorem with no
external labels gives
\[
g_2=
\begin{cases}
K(A+C),&0\le K\le A,\\
2AC-(2A-K)(C-K),&A<K<\min(C,2A),\\
2AC,&K\ge\min(C,2A).
\end{cases}
\tag{24}
\]
The overlapping boundary values agree. In particular there is no
new-group redundancy for K<=A. In the middle range it is
\(\Delta_2=K(K-A)\), and after saturation it is
\(K(A+C)-2AC\).
Thus the h=1 obstruction cannot simply be carried over to the useful
h=2, K<=A range. The actual relation map there is still unresolved.

## 6. Status and verification scope

The rank identity (9), its dual (12), the generic normal-form theorem
(13), the stationary implication (15), its conditional pair formula
(16), and the obstructions (19), (22)--(24) are symbolic results.
The proof never makes source relations or quotient matrices
independently generic.

The compact verifier checks the new stationary condition and local
pair promotion on the three fixed integer families from the retained
face report, and checks the intrinsic new-group ranks on small fixed
tuples. It uses the same integers at primes 1009 and 1013, no
rank-dependent retries, and stores no matrices.

Uniform onto Psi_H, and uniform existence of the required partial
old seeds, are not proved. In particular neither the stationary
criterion nor the dense normal form turns a point-count inequality
into independence. The full Friedland conjecture remains open here.
