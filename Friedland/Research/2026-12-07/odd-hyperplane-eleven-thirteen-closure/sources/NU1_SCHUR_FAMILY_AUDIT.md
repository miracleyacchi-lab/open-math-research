# Independent audit of the nu=1 actual Schur-family theorem

2026-12-07 JST. I read the full files
`geometry/NU1_SCHUR_FAMILY_SPAN.md` and
`geometry/EXTENDED_CORE_BORDER_AND_SCHUR.md` and checked their actual
equations, invariant-kernel reduction, detector, and final stacking
argument. No gap was found in the stated `h>=4` result. This auxiliary
theorem is not needed for the width-one proof of both parity tails.

The reviewed Schur-family file has SHA256
`306acb4f8e570b46aabc2119a95e2a6b213794dc41f8f9d4d7a885ad70ffbbbf`.
The separately reviewed width-one source has SHA256
`6580be9992c117cb50af1f8b8c4d6a83e8dce799b9acbafe47c6d6f4b01a30cb`.
Its statement and proof agree with `WIDTH_ONE_AND_ODD_TAIL_AUDIT.md`.

## 1. Exact hypotheses and fixed core

The theorem assumes `h>=4`, `a=2h+1`, `k=ceil(a/4)<h`, and
`gamma=4k-a` in `{1,3}`. The three lists of mixed factors can be
independent. Independent lists can be normalized simultaneously to
`(e_l,e_l,e_l)` by separate invertible maps on the three factors.

The core after all mixed arms has exactly the coordinate conditions

\[
F_i(l,l)=0\quad\text{for every }i\text{ and }l\le k,
\qquad F_l(l,*)=F_l(*,l)=0\quad(l\le k).
\]

The first conditions have `ak` independent entries. The second add
`2k(h-1)` entries, with no other overlaps: they concern first slice `l`,
and the diagonal overlap has already been removed. Therefore

\[
\dim K=a(h^2-k)-2k(h-1)=Z.
\]

The conditions `k<a` and `h²-k>=2h-2` needed by the preceding reduction
hold in this range.

## 2. The invariant common kernel is a valid reduction

Let `N` be the common kernel in `K` of all actual one-block Schur maps
on the determinant open. This is an intrinsic completion condition and
does not depend on the chosen row chart. The family allows an arbitrary
pure first basis, so every invertible coordinate change preserving the
mixed points transports admissible blocks within the same family.

The independent diagonal torus preserves the marked projective points.
All tensor coordinates have distinct weights under that full torus.
Consequently a nonzero invariant `N` contains a coordinate monomial.

If a coordinate of that monomial is marked, the primal shear
`e_unmarked -> e_unmarked+c e_marked` fixes every marked vector. Its
dual action adds a nonzero multiple of the corresponding unmarked
covector to the marked one; using the inverse action merely changes
the irrelevant sign of `c`. Subtracting the original monomial therefore
puts the monomial with that index replaced in `N`. Repeating in all
three factors yields a fully unmarked monomial.

The general linear groups on the unmarked subspaces carry any such
rank-one monomial to any other nonzero rank-one tensor in those
subspaces. Thus detecting one fully unmarked rank-one tensor is indeed
sufficient to show `N=0`. No open-set density of the row family in
projective dual space is assumed.

## 3. The kernel-preserving specialization and perturbation

The detector has the form `F=alpha tensor beta tensor chi`, with all
mixed first, second, and third factors respectively in the kernels of
these three covectors. This ensures `F` annihilates every mixed arm.
The restricted mixed-factor space is a product of linear spaces and
is irreducible. Independent lists are a nonempty open there because
`k<=h-1` and `k<=a-1`.

At the displayed specialization, mixed long factors are the starred
unit; groups of pure first coordinates have size four and one final
three, or size four and final groups three and two. Their count is
exactly `k` in either residue class. Each group's homogeneous four-row
map is injective. The associated functions after column rescaling are
`X³,X⁴,1,X²`. Four distinct positive roots would force the missing
coefficient of `X` to be nonzero by Vieta; hence the claimed full
column rank holds. Smaller groups extend to four distinct positive
nodes.

The three-group has nodes `1,2,3` and alpha values `1,-1,0`. Every
group-sum first factor lies in `ker alpha`. The chosen beta and chi
select reserved, not starred, coordinates, so the mixed long factors
lie in their kernels as well. The full homogeneous strip rank and the
nonzero augmented minor for `F` are polynomial open conditions after
denominators are cleared. They therefore persist simultaneously with
factor-list independence within this same restricted irreducible space.
Normalization then sends `F` to a fully unmarked rank-one tensor as
required by Section 2. An unrestricted perturbation, which would not
preserve `F` in the core, is not used.

## 4. Divided differences and the actual detector value

For `D_i X^n=(X^n-t_i^n)/(X-t_i)`, the annihilator functional satisfies

\[
\ell_i(1)=1,\quad\ell_i(X)=-t_i,\quad
\ell_i(X^n)=0\ (2\le n\le h),
\]

\[
\ell_i(X^{h+j})=(-1)^{j+1}t_i^{h+j}\ (1\le j\le h-1).
\]

The first recursion follows from the columns `D_i X³` through
`D_i X^(h+1)`. The columns `(X+t_i)D_i X^(h+1)` through
`(X+t_i)D_i X^(2h-1)` give the alternating higher values. Their leading
degrees are distinct, and evaluation at the `2h` other pure nodes is
an isomorphism on polynomials of degree at most `2h-1`.

The actual inhomogeneous right-hand side is
`-alpha_i D_i X^(h+1) D_i X⁴`. Its degree is `h+3<=2h-1`, using exactly
`h>=4`. The surviving coefficient weights are `1,2,3,2,1`, so

\[
\ell_i(D_i X^{h+1}D_i X^4)
=(1-2+3-2+1)t_i^{h+3}=t_i^{h+3}.
\]

The starred relation is therefore

\[
q_i(*)=t_i^{-3}p_i(*)+\alpha_i t_i^h.
\]

The general mixed head equations retain both core-tail correction
terms. They vanish for this detector because beta and chi annihilate
the starred coordinate. Hence the three free coefficient columns are
`(1,t_i,t_i^-3,t_i^-1)`. Their stated left null vector

\[
(-60/11,1,-36/11,85/11)
\]

is correct: after multiplication by `X³`, the polynomial is

\[
(X-1)(X-2)(X-3)(X+6/11)
=X^4-60X^3/11+85X^2/11-36/11.
\]

Its evaluation on the actual inhomogeneous column is

\[
\sum_{i=1}^3\alpha_i(85t_i^2-36)t_i^h/11
=(49-304\,2^h)/11\ne0.
\]

This verifies the signs as well as the scalar value. The other groups
do not enter that row combination. The case `h=3` is correctly
excluded: the product would have degree six, beyond the degree-five
interpolation domain. The proof does not silently reduce it by a
node polynomial.

## 5. Combining blocks and scope

With the same fixed mixed points, different blocks have independent
pure factor variables. Once the one-block row family spans `K*`, choose
one independent row from each new block until `Z` rows have been chosen.
This gives a nonzero stack minor. The cross-head commutator determinants
are nonzero polynomial opens on the same pure parameter product and
do not depend on the mixed factors, so the stack minor and all
cross-head opens coexist. This correctly preserves the actual shared
marks.

For `gamma=1`, stack rank is exactly `min(q,Z)`. For `gamma=3`, this
argument only proves rank at least `min(q,Z)` and full span for `q>=Z`.
It does not justify full span at `q>=ceil(Z/3)`. The proof states this
limitation explicitly.

For `m=h+2q` and `r=aq+k`, the exact slack is `q gamma-Z`. At `q>=Z`
it lies between zero and the denominator `4q+4h-1`, so the constructed
count is exactly `R_a(m)`. The stated threshold polynomials for odd
and even `h` follow by substituting `k=(h+1)/2` and `(h+2)/2` respectively.

This completes the independent mathematical review of the stated
nu=1 theorem. It does not establish the optimal gamma-three transfer,
the nu=3 family-span problem, all intermediate odd widths, or formal
Lean acceptance. No additional broad numerical scan was performed in
this audit.
