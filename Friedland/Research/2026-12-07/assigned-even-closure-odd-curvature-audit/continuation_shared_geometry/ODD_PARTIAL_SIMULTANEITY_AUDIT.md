# Independent check of the odd partial construction's simultaneous limits

2026-12-07 JST. Reviewed source:
`continuation_coupled_rows/ODD_PARTIAL_RANK.md`, Sections 3–6.
Reviewed file SHA256:
`5c3bb899094157b60763f62310585c3cecd44600622fabf0394e9fcedc4b18e1`
(16,450 bytes; Git blob `f5eadcbff7a599fc5c9dded4472a3872bad0e847`).
This is a symbolic paper review. No additional numerical test was run.

## Conclusion

The simultaneous cross-head elimination and successive `epsilon`, `eta`
limits in that proof are valid. Together with the explicitly checked local
equations, they support the stated exact partial conormal dimension

\[
(2t+3)\,[h^2-(2(t-h)+1)q-k]_+,
\quad 1\le h\le t,\quad q\ge1,
\]

for the specified pure points and the `k` mixed first-factor arms. This
does not prove injectivity of the omitted mixed long-factor arms.

## 1. The cross-head coefficient matrix

At zero exceptional tails, choose head coordinates in each width-two block
so that its three ordered head lines are `(1,lambda_j)`, for three fixed
distinct eigenvalues. This is equivalent to the canonical three ordered
lines in the source by a head basis change. Let `L_b` act on the dual of
the exceptional three-dimensional first summand with these eigenvalues,
in the dual basis of block `b`'s three first factors.

Write the four coefficient vectors of a cross-head tensor from block `b`
to block `c` as `G_00,G_01,G_10,G_11`. The long-factor arms from its two
ends give exactly

\[
G_{0\nu}+L_bG_{1\nu}=0,\qquad
G_{\mu0}+L_cG_{\mu1}=0.
\]

Consequently `G_01=-L_bG_11`, `G_10=-L_cG_11`, and the two expressions
for `G_00` leave

\[
[L_b,L_c]G_{11}=0.
\]

An invertible commutator makes the full twelve-dimensional cross-head
coefficient system invertible, not merely an injective restriction of an
otherwise overdetermined system. For the displayed source witness
`M=diag(0,1,2)` and `N=SMS^{-1}`, direct multiplication gives

\[
[M,N]=
\begin{pmatrix}
0&-1/2&1\\
-1/2&0&-1/2\\
-2&1&0
\end{pmatrix},\qquad \det[M,N]=-1.
\]

Thus each pairwise determinant is a nonzero polynomial on the product of
first-factor basis spaces. There are finitely many block pairs, so their
opens intersect. These bases can be fixed before choosing any tail or
interpolation product.

## 2. Perturbed tails add right sides, not constraints

Set the exceptional third tails in block `b` to
`u_b=epsilon U_b`, `v_b=epsilon V_b`, while its first two tails vanish.
In the cross-head equations the coefficient vectors of `G` are unchanged.
Every new term comes from evaluating a core tail against a local strip of
the other block, and therefore enters the right side. The same invertible
twelve-dimensional matrix solves every cross-head block uniquely for
arbitrary local strips and core tensor.

There is no remaining compatibility equation on those local data. This
point is essential: if the commutator were singular, separate local
calculations would not suffice.

The radial equation of an external paired point has both long heads in
its own head block. Its evaluation uses only that block's head entries,
its two strips, and the common core. The eliminated cross-head entries
therefore never enter the local interpolation equations. Pure first arms
at exceptional points have the same support property. Long arms in other
first summands do not constrain the exceptional component.

## 3. The successive limits are in the right order

For fixed nonzero `eta`, the `h` chosen external pairs give an invertible
strip interpolation system at `epsilon=0`. In the source's coordinates,
the third scalar's two-by-two coefficient matrix is
`[[1,-1],[-2,1]]`; the other two scalar systems are diagonal. Hence the
solved strips are rational functions regular at `epsilon=0` for this
fixed `eta`.

The exact local compatibility row is

\[
\epsilon\phi_j(V_1)+\epsilon\psi_j(U_1)
     +\epsilon^2F_j(U_1,V_1)=0.
\]

Dividing by `epsilon*eta` and taking `epsilon -> 0` first yields the
three nonzero scalar multiples `-2,-3,7` of the same product evaluation
`F_j(U_1,V_1)`. The term `epsilon/eta` vanishes because `eta` is held
nonzero at this stage. Taking the limits in the opposite order would not
justify the displayed calculation.

After this first limit, the solved strips are `O(eta)`. The remaining
external pure points have unscaled freely chosen tails, so their radial
equations tend as `eta -> 0` to evaluations at their own rank-one tail
products. This yields `2(t-h)` further common products per head block,
in addition to the compatibility product.

Although the exceptional first-factor bases differ between head blocks,
each triple of compatibility rows is an invertible change of the three
global first-coordinate evaluations at one product. Thus these are still
common product evaluations on the entire exceptional component. The
blocks' actual head/tail parameters are independent, so their product
slots can be chosen independently.

The argument gives a nonzero minor after successive rational limits.
Choose generic nonzero `eta` to lift the last limit, and then generic
nonzero `epsilon` to lift the first. A single power-parameter curve is
unnecessary for existence. Cross-head determinants remain invertible
throughout because their coefficient matrices do not depend on those
tail scales.

## 4. Why intersecting the component witnesses is legitimate here

The partial system includes all arms of pure points, but only the first
arms of mixed core points. Every pure first factor lies in a single
summand. Its two long-factor arms therefore constrain just that summand;
its first arm separates into one independent equation in each summand.
Mixed first arms similarly impose a common evaluation separately on
each first-coordinate component. The conormal system is consequently
block diagonal by first-factor summands.

For a fixed paired summand, its external points supply `2t+1` rank-one
products per width-two block. `2h` of them solve its `4h` strip variables
at a repeated-derangement witness, leaving `2(t-h)+1` common evaluation
slots after the interpolation-tail scale tends to zero. Its witness is
allowed to make the exceptional component's own determinant singular:
it proves a nonzero polynomial rank minor on the full irreducible
parameter space. The exceptional rank minor and each paired rank minor
are separate nonempty opens there, and their intersection gives the sum
of their ranks because the system is block diagonal.

This reasoning would not establish joint arbitrary residual positions
after adding mixed long arms, which couple the summands. The source
correctly leaves that further map unproved.

Finally, the matching lower bound is the direct tangent-dimension count

\[
(2t+3)m^2-(2t+3)q((2t+3)+2m-2)-(2t+3)k
=(2t+3)[h^2-(2(t-h)+1)q-k].
\]

Taking the nonnegative part and combining it with the constructed upper
bound establishes exactness for the partial construction.
