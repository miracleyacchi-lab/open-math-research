# Exact odd partial rank when the core is larger than the paired count

Date: 2026-12-07 JST. Paper-level algebraic proof; no Lean claim.
The assigned original parent is unchanged. This result does not assert that
the additional mixed long-factor arms fill the entire tensor space.

## Statement

Let `t>=1`, `h>=t+1`, `q>=1`, and `0<=k<=h^2`. Put

\[
a=2t+3,\qquad m=h+2q,\qquad \nu=2h-2t-1>0.
\]

Use the actual restricted parameter space in the previously proved odd
partial theorem: one first-factor summand of dimension three, `t` summands
of dimension two, and `q` two-dimensional head blocks in each long factor.
Each block contains three full tangent points in the three-dimensional
summand and two in each pair. There are `aq` pure points. All their head
coordinates and core tails are free actual factor variables. Add `k`
generic core products, retaining their first-factor arms only.

Then the generic dimension of the annihilator of these partial tangents is

\[
\boxed{\delta_{\rm partial}=a(h^2-k)+a\nu q.} \tag{1}
\]

More precisely, after eliminating head-by-head entries, restriction to
the first-factor-valued `h`-by-`h` core is a surjection onto the cores
annihilating the `k` marked products. Its kernel has dimension `a nu q`.
Thus the core coordinates are unrestricted except for the actual marked
radial equations; there are `a nu` homogeneous strip variables per block.

For more than `h^2` marks, the same argument gives
`a[h^2-k]_+ + a nu q`; we only need the range stated above.

## Definitions and prior equations

The affine tangent at a genuine triple `(x,y,z)` is the image of

\[
(u,v,w)\longmapsto u\otimes y\otimes z+
x\otimes v\otimes z+x\otimes y\otimes w.
\]

The partial map here contains all three arms at pure points and only
`A tensor y_l tensor z_l` at marks. Its conormal means the annihilator of
its image, not an independently chosen residual subspace.

The exact own-point and cross-head elimination from
the prior `continuation_coupled_rows/ODD_PARTIAL_RANK.md`, Sections 3–4, applies without the old
restriction `h<=t`. For pairs, distinct first-factor slopes eliminate
cross-head entries. For the three-dimensional summand, the invertible
commutator open eliminates them. In every block the remaining variables
are the core and strips. All right-hand sides depend linearly on the
core; they do not impose a new condition when the strip coefficient
matrix is surjective.

## A two-dimensional summand

In one block there are `4h` strip coordinates and `2t+1` external pure
points, each giving two scalar radial equations. Their strip coefficient
matrix has rank `4t+2` on a nonempty open.

Here is an explicit witness for that rank, independent of the core
right-hand side. Set the target pair's own heads to the coordinate
vectors and its own tails to zero. In coordinates `j=1,...,t`, take one
external point with heads `(e_0,f_1)` and another with heads
`(e_1,f_0)`, with core tails the corresponding two basis vectors.
The first edge selects one strip of each first coordinate; the second
edge selects the two remaining strips. These give four independent
coordinates per `j`. Use the last external point on the first edge with
the unused `(t+1)`st pair of basis tails. It gives two further
independent coordinates. This is possible because `h>=t+1`.

These are actual external point parameters in the unrestricted family.
The three points belonging to the three-dimensional summand do not
need to retain a special normalization in this pair-specific witness.
The resulting nonzero rank minor intersects all other required opens.

There remain `4h-(4t+2)=2 nu` free strip coordinates in this block,
and every core tensor has a lift. This holds for every pair and block.

## The three-dimensional summand

Use the exact canonical local equations from the prior proof. Write the
six strip covectors as `phi_i,psi_i`, for `i=1,2,3`. Its three own-point
compatibilities are

\[
\phi_i(v)+\psi_i(u)+F_i(u,v)=0. \tag{2}
\]

There are `2t` external points and hence `6t` external radial equations.
For each `j=1,...,t`, use the two interpolation edges and tails

\[
(e_0,f_1;\eta U_j,\eta V_j),\qquad
(e_1,f_0;\eta U_j,2\eta V_j).
\]

Keep `eta` nonzero. Put
`u=epsilon U_(t+1)`, `v=epsilon V_(t+1)`.
At `epsilon=0`, the external equations solve the six strip coordinates
at every `j<=t`. For scalar components one and two the relevant
two-by-two systems are diagonal after row permutation. For component
three the coefficient matrix is `[[1,-1],[-2,1]]`, of determinant `-1`.
The factors `eta` are nonzero.

Divide each equation (2) by `epsilon`, and let `epsilon` tend to zero.
Its strip part is

\[
\phi_i(V_{t+1})+\psi_i(U_{t+1}),\qquad i=1,2,3.
\]

These three rows are independent and involve coordinates not used by
the `6t` interpolation pivots. The core term in (2), after this division,
is `epsilon F_i(U_(t+1),V_(t+1))`; its value is immaterial to
surjectivity of the strip coefficient map. Consequently a
`(6t+3)`-row minor is nonzero for generic nonzero `epsilon`.

There remain `6h-(6t+3)=3 nu` free strips in the block, again with a
lift for every core tensor. The first-factor basis may be chosen in the
commutator open; the local calculation is in that basis and works for
each such choice. Cross-head eliminations add no compatibility.

## Simultaneity and exactness

There are finitely many nonzero minors and denominators. Their
conditions are nonempty Zariski opens in the same irreducible product
of actual factor parameter spaces. Intersecting these opens is valid:
the partial conormal is block diagonal by first-factor summands and
no mixed-arm residual subspaces are independently prescribed here.

The `k` marked rank-one products generically span a `k`-dimensional
subspace of the `h^2`-dimensional matrix core. This follows by choosing
distinct coordinate products for a witness. Thus the marked radial
equations leave exactly `a(h^2-k)` core dimensions. The homogeneous
strip kernels have total dimension
`q(3 nu+t*2 nu)=a nu q`. This proves (1) and the stated restriction
surjection.

The count also agrees with the direct original tangent capacity:

\[
am^2-aq(a+2m-2)-ak=a(h^2+\nu q-k).
\]

This equality checks the arithmetic; the surjective strip witnesses
above prove that the upper bound on rank is attained.

## Consequence and exact remaining problem

Take the critical count `r=ceil(am^2/(a+2m-2))` and `k=r-aq`.
The omitted mixed long arms act on the actual partial conormal above.
They include the core arms and four head equations per mark per block.
When `a>=7` and `h` is `t+1` or `t+2`, the homogeneous strip part can
be killed by the small-core universal border theorem (proved separately
in the accompanying geometry note), provided `4k>=a nu`.
The resulting extra equations are actual Schur rows on the same core
quotient for all blocks. Their required joint rank is not a consequence
of (1) or of the border theorem.

## Pinned source

The prior exact three-dimensional equations and cross-head proof are
`Friedland/Research/2026-12-07/assigned-even-closure-odd-curvature-audit/`
`continuation_coupled_rows/ODD_PARTIAL_RANK.md` in the previous research
publication, commit `65bee6fd98da973b14c42eecf751ac1ca5edb95a`.
The source blob is `3720446697855750bc81b038bff530656a2516e7`.
The source copy and exact path are recorded in the accompanying
source manifest. This note is a continuation of that algebraic proof,
not a claim of literature priority or formal acceptance.
