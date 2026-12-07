# Independent review of the extended odd partial theorem

2026-12-07. Review of EXTENDED_PARTIAL_THEOREM.md, initial reviewed
SHA-256 0c220dc8d5b53f12a864e74348adfdbd79576c201dd62760b3df2f0f62ca7fd4.
This review reconstructs the strip coefficient ranks and the simultaneous
open argument. No additional numerical rank scan was run.

## Verdict

The main partial theorem is sound in its full stated range

\[
t\ge1,\qquad h\ge t+1,\qquad q\ge1,\qquad 0\le k\le h^2.
\]

It proves an actual restriction surjection to the marked matrix core,
with homogeneous strip kernel of dimension \(a\nu q\), and therefore
exact partial corank

\[
a(h^2-k)+a\nu q,\qquad a=2t+3,\quad \nu=2h-2t-1.
\]

There is one scope amendment to the initial version's final consequence:
the separately supplied homogeneous-border note proves its head-rank
claim for \(a\ge7\) and \(h=t+1,t+2\). Its invocation should be explicitly
restricted to that range, rather than appearing to cover the partial
theorem's \(a=5\) and arbitrary larger \(h\) as well. This does not affect
the partial theorem itself.

## 1. Two-dimensional component: the strip minor is genuine

Choose the target pair's first factors as a basis and its two own heads
as the coordinate vectors in both long factors; set its own tails to
zero. After the own long arms and radial equations, its four remaining
strip covectors can be denoted
\(\phi_1,\psi_1,\phi_2,\psi_2\).

An external point on head edge \((e_0,f_1)\), with tails \(U,V\),
has strip coefficients

\[
\psi_1(U),\qquad \phi_2(V)
\]

in the two scalar first coordinates. An external point on
\((e_1,f_0)\) gives instead

\[
\phi_1(V),\qquad \psi_2(U).
\]

Take those two edges with the \(j\)-th core basis vectors for every
\(j=1,\ldots,t\). They give \(4t\) distinct strip-coordinate pivots.
There are exactly \(2t+1\) external pure points, so the final one may
use the first edge with the unused \((t+1)\)-st basis tails, giving
two more distinct pivots. The resulting coefficient rank is precisely
\(4t+2\), leaving \(4h-(4t+2)=2\nu\) free strips.

This is a coefficient-matrix rank statement with the core held arbitrary.
Thus every right-hand side supplied by a core tensor can be solved;
it is stronger than a dimension count on the full matrix.

The three exceptional external points may have special or repeated head
lines in this pair-specific witness. That is legitimate. This witness
uses no inverse of their head matrices, only the target pair's own
invertible heads. Its nonzero coefficient minor is a nonzero polynomial
on the unrestricted parameter space. It can then be intersected with
the separate nonempty opens requiring the other components' head
matrices, slopes, and strip minors to be nondegenerate.

## 2. Exceptional component: unused coordinates supply the three rows

Use the exact canonical equations from the pinned prior proof. The
three own-point compatibilities are

\[
\phi_i(v)+\psi_i(u)+F_i(u,v)=0,\qquad i=1,2,3.
\]

At \(u=v=0\), the two external edge points at core coordinate \(j\)
select the four pairwise strip pivots in components one and two.
In component three their coefficient matrix on
\((\phi_3(V_j),\psi_3(U_j))\) is

\[
\begin{pmatrix}1&-1\\-2&1\end{pmatrix},
\]

with determinant \(-1\). Nonzero tail scale factors do not change this
rank. For \(j=1,\ldots,t\), these give \(6t\) independent coefficient
rows, supported only in those \(t\) coordinates.

Now set

\[
u=\epsilon U_{t+1},\qquad v=\epsilon V_{t+1}.
\]

Divide each own compatibility by \(\epsilon\). Its strip coefficient
is exactly

\[
\phi_i(V_{t+1})+\psi_i(U_{t+1}),
\]

and its core right-hand side is
\(-\epsilon F_i(U_{t+1},V_{t+1})\).
At \(\epsilon=0\), these three rows use coordinates disjoint from the
\(6t\) interpolation pivots. Choosing one of the two new coordinates
for each \(i\) produces a nonzero block-triangular
\((6t+3)\)-square minor.

The divided system is rationally row-equivalent to the actual one at
nonzero \(\epsilon\). Therefore the original minor has a nonzero leading
coefficient, with a harmless factor \(\epsilon^3\); it is nonzero for
generic nonzero \(\epsilon\). This proves coefficient rank \(6t+3\),
not merely rank of a limiting system with different equations.
Every core right-hand side lifts, and the free strip count is
\(6h-(6t+3)=3\nu\).

The calculation is invariant under the chosen exceptional first-factor
basis: that basis only changes the coordinates of the common core and
the block's strips. Hence it can be chosen inside the nonempty
cross-head commutator open.

## 3. Cross-head entries and simultaneous opens

The prior exact cross-head equations have the same coefficient matrix
at nonzero tails as at zero tails. The tails change their right-hand
sides through strip and core evaluations. An invertible commutator
therefore eliminates every cross-head entry uniquely, with no new
compatibility on core or strips. Nothing in that argument requires
\(h\le t\).

Radial equations of a pure point in head block \(b\) involve its own
head block and the common core. Consequently, after cross-head
elimination, the strip coefficient equations remain block-local.
They also separate by first-factor summands: pure long arms lie in
their own summand, and the first arm imposes one independent scalar
radial equation on every first coordinate.

For each component and head block, the reviewed witnesses prove a
nonzero coefficient minor on the same unrestricted actual-factor
parameter space. That space is irreducible. Every required determinant
and denominator is a nonzero polynomial there, so their finitely many
nonempty opens intersect.

No independent choice of a residual core plane is made. At a point of
that intersection, all right-hand sides lift simultaneously because
each actual strip coefficient matrix has full row rank. The core
coordinates may be shared by every block without creating a new
compatibility condition: arbitrary core values are allowed in every
surjective local system.

This is the relevant distinction from an invalid argument that
separate rank statements imply transverse coupled residual subspaces.
Here the assertion is actual surjectivity onto each local equation
space, with a common arbitrary right-hand side.

## 4. Marks and exactness

The first arm of a mark in the common core imposes only its rank-one
matrix evaluation on the core. It involves no strip variable.
The \(k\le h^2\) generic marked products are independent, witnessed
by distinct coordinate products, and therefore impose exactly \(ak\)
independent core equations.

The restriction surjection leaves \(a(h^2-k)\) core dimensions. The
homogeneous strip kernels contribute independently

\[
q(3\nu+t\cdot2\nu)=a\nu q.
\]

This proves the asserted exact sequence and exact dimension. For
\(k>h^2\), the core saturates and the strip kernel remains; the optional
formula \(a[h^2-k]_++a\nu q\) is also valid.

The independent arithmetic identity

\[
am^2-aq(a+2m-2)-ak=a(h^2+\nu q-k)
\]

agrees with the result for \(k\le h^2\), but was not used as a substitute
for the coefficient-rank proof.

## 5. What this establishes and what it does not

Combined with the separate border proof in
geometry/EXTENDED_CORE_BORDER_AND_SCHUR.md, for \(a\ge7\) and
\(h=t+1,t+2\) at the critical count:

- the extended pure strip coefficient rank is now justified;
- the mixed head rows kill the homogeneous strip parameters on a
  simultaneous actual-factor open;
- in the missing-old-core regime \(k<a\), the independent arithmetic
  note proves \(h^2-k\ge2h-2\), so the mixed core arms have rank
  \(2k(h-1)\);
- the original full conormal is the kernel of the actual block Schur
  maps on a fixed \(Z\)-dimensional core space.

The arithmetic relation \(q\gamma-Z=\sigma\) does not determine the
rank of those remaining Schur rows. Their actual family spanning,
especially the single-row \(\gamma=1\) case, remains an additional
geometric problem. Neither this review nor the staged literal rank
checks replace that step.
