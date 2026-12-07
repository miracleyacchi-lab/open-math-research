# A uniform actual Schur-family spanning theorem for nu=1

2026-12-07 JST. This note completes the one-block family-span step of
`EXTENDED_CORE_BORDER_AND_SCHUR.md` when `a=2h+1>=9`, with the smallest
stable mixed count. It uses actual common marks and arbitrary actual pure
first bases. It does not assert that three Schur rows in a block are
independent of every previously chosen block row space.

## 1. The theorem and its consequence

Let

\[
h\ge4,\qquad a=2h+1,\qquad
k=\left\lceil\frac a4\right\rceil<h,\qquad
\gamma=4k-a\in\{1,3\}.
\]

Fix `k` generic mixed points in the `h`-square core. Their first vectors
and each of their two long-factor lists are independent. Put

\[
U=h^2-k,\qquad Z=aU-2k(h-1).
\tag{1}
\]

For one width-two pure block, use `a` actual points whose first vectors
form an arbitrary basis. On the nonempty determinant open of the preceding
note, its free strips have dimension `a`, its mixed head map is injective
on those strips, and it leaves `gamma` actual Schur rows on the same fixed
`Z`-dimensional core space `K`.

**Theorem.** The union of these actual one-block Schur row spaces spans
`K*` as the pure block factors vary. The same mixed points are used in all
blocks.

Consequently, `q` independent pure blocks give a full original tangent
span whenever

\[
q\ge Z,\qquad m=h+2q,\qquad r=aq+k.
\tag{2}
\]

This `r` is the expected rank throughout (2). For `gamma=1`, the exact
generic full conormal dimension for arbitrary `q` is `[Z-q]_+`.
For `gamma=3`, the proof gives the safe upper bound `[Z-q]_+`; it does
not establish the sharper `[Z-3q]_+`.

## 2. Coordinate marks and the invariant common kernel

Because `k<h` and `k<a`, independent generic lists of mixed factors can
be sent by three invertible linear changes of coordinates to

\[
(x_l,y_l,z_l)=(e_l,e_l,e_l),\qquad 1\le l\le k.
\tag{3}
\]

The actual pure-block family with an arbitrary first basis is preserved
by these transformations. The core space after all mixed arms is the
coordinate subspace `K` defined by

\[
F_i(l,l)=0\quad(1\le i\le a,\ 1\le l\le k),
\qquad F_l(l,*)=F_l(*,l)=0\quad(l\le k).
\tag{4}
\]

The first displayed condition means all first slices `i`, and every
marked diagonal `l`. Its dimension is (1), by the core calculation in
the preceding note.

Let `N` be the intersection of the kernels of all actual one-block Schur
maps on their determinant open. This definition is intrinsic: `F` belongs
to `N` precisely when it can be completed to a conormal tensor for every
admissible pure block, with the same fixed mixed points. In particular,
it is independent of the row charts used to define individual Schur maps.

The full independent diagonal torus in the three core factors preserves
the projective marked points (3), and preserves the actual block family.
Thus `N` is torus invariant. All coordinate tensor monomials have distinct
torus weights, so `N` is spanned by a subset of the coordinate monomials
allowed by (4).

There is also a useful shear action. If `u` is an unmarked basis index
and `i` is marked, the transformation

\[
e_u\longmapsto e_u+c e_i,
\qquad e_v\longmapsto e_v\ (v\ne u)
\]

fixes every marked vector. On dual coordinates it replaces the marked
covector by itself plus a multiple of an unmarked covector. Applying this
to a coordinate tensor in `N` and subtracting the original tensor replaces
one marked factor index by an unmarked one. Repeat separately in the three
factors.

Therefore, if `N` were nonzero, it would contain a tensor monomial with
all three indices unmarked. The general linear groups of the unmarked
subspaces act transitively on their nonzero rank-one tensors. It follows
that a **single actual Schur row detecting one fully unmarked rank-one
tensor** proves `N=0` and hence the theorem.

This reduction does not assume that the Schur family fills an open subset
of projective `K*`. Only its linear span is at issue.

## 3. A kernel-preserving way to construct the detector

It is convenient to construct the detector before normalizing the marks.
Fix nonzero covectors `alpha,beta,chi` and the rank-one core tensor

\[
F=\alpha\otimes\beta\otimes\chi.
\tag{5}
\]

Require all mixed factors to lie respectively in

\[
x_l\in\ker\alpha,\qquad
y_l\in\ker\beta,\qquad z_l\in\ker\chi.
\tag{6}
\]

Then `F` annihilates every arm at those core points. The parameter space
in (6) is irreducible, and independent lists are a nonempty open because
`k<=h-1` and `k<=a-1`.

We first exhibit full free-strip rank and a nonzero Schur evaluation on
`F` at a specialization in this space, allowing repeated marked products.
These are nonzero minor conditions after denominators are cleared, so
their open intersects the factor-list independence opens **inside the
same kernel-restricted space (6)**. Normalize those independent lists
to (3). Extending each list to a basis of the corresponding kernel sends
`F` to a fully unmarked rank-one coordinate tensor. This transports the
actual detector required in Section 2.

The kernel restriction in this perturbation is essential. An unrestricted
perturbation of the marks would not preserve the fixed tensor (5) in their
core conormal.

## 4. The actual border specialization

Use the universal odd-border monomial construction with old width `h`,
first dimension `a=2h+1`, and pure first basis the coordinate basis.
Choose distinct positive pure head nodes `t_i`, with the other head node
`s_i=t_i^2`. There are `h-1` reserved core coordinates and one starred
coordinate. Let

\[
Z_i=(t_i^3,t_i^4,\ldots,t_i^{h+1};\ t_i),
\]

\[
Y_i=(t_i^{h+1},t_i^{h+2},\ldots,t_i^{2h-1};\ t_i^3),
\tag{7}
\]

where the final entry is the starred coordinate. All mixed long factors
are initially the starred unit vector.

If `a=3 mod 4`, partition the first slices into groups of four and one
group of three. If `a=1 mod 4`, partition them into groups of four,
one group of three, and one group of two. The numbers of groups are
exactly `ceil(a/4)` in both cases. For each group, the corresponding
mixed first vector is the sum of its first-coordinate vectors.

For homogeneous core tensor zero, each group of at most four has an
injective four-row head map, as proved in the preceding note. Thus all
`a` free strip parameters are killed. The three-group contributes one
surplus row; the two-group, when present, contributes two more.

Give the three-group the head nodes

\[
(t_1,t_2,t_3)=(1,2,3).
\]

The remaining nodes can be any other distinct positive numbers. Choose
`alpha` to have values `(1,-1,0)` on this group and zero on every other
first slice. Choose `beta` to select the `Y` reserved coordinate of
power `h+1`, and `chi` to select the `Z` reserved coordinate of power 4.
Thus `alpha` annihilates every mixed first vector, and `beta,chi`
annihilate the starred mixed long factors. Conditions (6) hold exactly.

## 5. The divided-difference coefficient

For fixed `i`, write

\[
D_iX^n=\frac{X^n-t_i^n}{X-t_i}.
\]

As in the border proof, let `ell_i` be the linear functional on
polynomials of degree at most `2h-1` which annihilates the corner and
reserved-variable columns and satisfies `ell_i(1)=1`. Its values are

\[
\ell_i(X)=-t_i,\qquad
\ell_i(X^n)=0\quad(2\le n\le h),
\]

\[
\ell_i(X^{h+j})=(-1)^{j+1}t_i^{h+j}
\quad(1\le j\le h-1).
\tag{8}
\]

Indeed, the columns `D_iX^3,...,D_iX^{h+1}` give the vanishing through
degree `h`. The columns `(X+t_i)D_iX^{h+1},...,
(X+t_i)D_iX^{2h-1}` then give the displayed alternating recursion.

For our chosen tensor (5), the inhomogeneous radial equations have
right side `-alpha_i D_iX^{h+1}D_iX^4` after multiplication by `X+t_i`.
The polynomial degree is `h+3<=2h-1`, precisely because `h>=4`.
No reduction by the node polynomial is being silently used.

The product coefficient counts are `1,2` in degrees zero and one, and
`3,2,1` in degrees `h+1,h+2,h+3`. All intervening terms vanish under
(8). Consequently

\[
\ell_i(D_iX^{h+1}D_iX^4)
=(1-2+3-2+1)t_i^{h+3}
=t_i^{h+3}.
\tag{9}
\]

Writing `v_i=p_i(*)`, the exact starred compatibility relation is now

\[
q_i(*)=t_i^{-3}v_i+\alpha_i t_i^h.
\tag{10}
\]

The signs follow from
`p_i(*)-t_i^3 q_i(*)=-alpha_i ell_i(D_iX^{h+1}D_iX^4)`.

## 6. A nonzero actual Schur row

Because both `beta` and `chi` vanish on the starred coordinate, the
core-tail correction terms `F_i(Y_i,*)` and `F_i(*,Z_i)` in the mixed
head formulas vanish for our test tensor. They have not been omitted from
the general map; they are zero for this specific detector.

On the three-group, the free-strip coefficient columns are

\[
H(t_i)=(1,t_i,t_i^{-3},t_i^{-1})^T.
\]

A left null vector is

\[
\left(-\frac{60}{11},\ 1,\ -\frac{36}{11},\ \frac{85}{11}\right),
\tag{11}
\]

because its polynomial after multiplication by `X^3` is

\[
(X-1)(X-2)(X-3)(X+6/11)
=X^4-\frac{60}{11}X^3+\frac{85}{11}X^2-\frac{36}{11}.
\]

Combining the four actual head equations by (11) cancels every `v_i`.
Using (10), the remaining evaluation on (5) is exactly

\[
\sum_{i=1}^3\alpha_i
   \frac{85t_i^2-36}{11}\,t_i^h
=\frac{49-304\,2^h}{11}\ne0.
\tag{12}
\]

The other groups have no effect on this linear combination. In the
`gamma=3` case, the two-group's surplus rows can be ignored for this
single detection argument.

This proves that the core tensor (5) has no conormal completion for this
actual block, although the homogeneous strip map is injective. Equivalently,
an augmented minor formed by appending its inhomogeneous column is nonzero.
The kernel-preserving perturbation in Section 3 supplies independent
common marked factors and then the fully unmarked coordinate detector.
Sections 2–3 now prove the Schur-family spanning theorem.

## 7. Combining blocks and exact expected-rank tails

For fixed coordinate marks, choose independent actual Schur rows
successively from the spanning family. One row is selected from each
new pure block. A nonzero `min(q,Z)` minor results on the product of
independent block parameter spaces. The extra cross-head determinant
conditions are independent nonempty opens on that same irreducible space,
so they coexist with this minor. This justifies actual simultaneous
gluing with all marks fixed.

For `gamma=1` there is at most one residual row per block, so the resulting
rank is exactly `min(q,Z)`. For `gamma=3`, it is a sufficient lower bound
on the rank, not a formula for the entire stack.

At `m=h+2q` and `r=aq+k`, the parameter slack is

\[
\sigma=r(a+2m-2)-am^2=q\gamma-Z.
\]

When `q>=Z`, it is nonnegative. Also

\[
\sigma<4q+4h-1=a+2m-2,
\]

because `gamma<=3`. Hence

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

The full tangent conclusion is therefore at the exact expected count,
not at an overcount. The original bounded integer witness follows from
the usual degree-`2am^2` maximal-minor grid argument.

For `h` odd (`a=3 mod 4`), the first width in this construction is

\[
h+2Z=(2h-1)(2h^2-1).
\]

For `h` even (`a=1 mod 4`), the safe first width is

\[
h+2Z=4h^3-2h^2-6h+2.
\]

These cover the width parity `m=h mod 2`. The odd-`h` threshold agrees
with a previously recorded odd grid tail; this note is a different actual
mixed-map proof, not a literature-novelty claim. The opposite width parity
and the optimal three-row transfer are not proved by this theorem alone.

## Dependencies and limitations

The exact strip/head reduction and its common-open proof are in
`EXTENDED_CORE_BORDER_AND_SCHUR.md`. The underlying odd-border construction
is pinned to Git blob `8a13ad2749218954d25d2368d71983664490c57e` in the
source repository. This note's detector uses only groups of size at most
four; it does not depend on the finite five-slice gadget.

No broad numerical experiment is used in the proof. The formula (12)
is a uniform rational nonvanishing certificate. The case `h=3,a=7`
does not satisfy the polynomial degree bound in Section 5 and is not
included; its square family already has separate recorded certificates.
No Lean verification, optimal gamma-three rank, full odd-sector closure,
or new-to-literature generic ranks are claimed.
