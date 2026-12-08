# Sharp image dimension for fixed shared first factors

2026-12-08. The root researcher proposed this image-dimension refinement
and its slot construction. `/root/uniform_proof` checked the symbolic
argument in discussion and wrote the complete proof below. A separate
review of this exact manuscript is to be recorded by its final hash;
that file-level review is distinct from the preceding discussion.

This is a paper proof over `C`, without new finite tests or a Lean
formalization. It supplements, and does not modify, `PROOF.md` in this
directory, SHA256
`84bf156d72afd622eafe57040324d81e8e5ac1eb078d2ff80b09233ae9c3dbd8`.

## 1. Definitions and theorem

Let `V,E` be complex vector spaces with

\[
\dim V=w\ge2,\qquad\dim E=u\ge1,
\qquad1\le q\le wu,\qquad c=wu-q.
\]

Fix an **ordered** list of nonzero vectors
`ell_1,…,ell_q∈V` that is full spark: every sublist of at most `w`
vectors is linearly independent. The vectors remain fixed throughout.
Let

\[
T=V\otimes E,\qquad F_\alpha=\ell_\alpha\otimes E\subset T,
\qquad\dim F_\alpha=u.
\]

Projective space `P(E)` parametrizes one-dimensional subspaces of `E`.
On the open set

\[
\Omega=\left\{([v_1],\ldots,[v_q])\in(\mathbf P(E))^q:
\ell_1\otimes v_1,\ldots,\ell_q\otimes v_q
\text{ are independent}\right\},
\]

define the rational Grassmann map

\[
\Phi: (\mathbf P(E))^q\dashrightarrow\operatorname{Gr}(q,T),
\qquad ([v_\alpha])_\alpha\longmapsto
S=\langle\ell_\alpha\otimes v_\alpha\rangle_\alpha.
\tag{1}
\]

The set `Ω` is nonempty. Indeed, distribute the `q≤wu` labels among
`u` coordinate slots with at most `w` labels per slot, and take `v_α`
to be that slot's coordinate vector. Full spark makes the resulting
products independent. Thus `Ω` is a dense open subset of the smooth
irreducible variety `(P(E))^q`. Write `Z` for the closure of its image.

**Theorem.** For this fixed full-spark list,

\[
\boxed{\dim Z=q\min(u-1,c).}\tag{2}
\]

More precisely:

1. For general points of `Ω`, simultaneously for every label,
   \[
   \dim(S\cap F_\alpha)=\max(1,u-c).\tag{3}
   \]
2. If `c≥u−1`, the map `Φ` is birational onto `Z`. The rational
   inverse recovers each line from `S∩F_α`.
3. The map is dominant onto `Gr(q,T)` exactly when `c<u`. At the
   boundary `c=u−1` it is birational onto that Grassmannian.
4. If `0≤c<u`, there is a nonempty open subset of `Gr(q,T)` over
   which each fiber of `Φ|Ω` is a nonempty open subset of
   \[
   \prod_{\alpha=1}^q\mathbf P^{\,u-c-1}.
   \tag{4}
   \]
   Its dimension is `q(u−c−1)`. The spanning condition is a joint
   open condition on this product; the fiber need not be a product
   of separately specified open subsets.

Statements 2 and 4 agree at `c=u−1`: all projective factors in (4)
are points. The case `u=1` is included, with `P(E)` a point.

## 2. The exact differential formula

Take a point of `Ω` and set

\[
s_\alpha=\ell_\alpha\otimes v_\alpha,
\qquad d_\alpha=\dim(S\cap F_\alpha).
\]

The `s_α` form a basis of `S`. The Grassmann tangent space is
`Hom(S,T/S)`. A variation of the `α`th factor changes its basis vector
by `ell_α⊗dot v_α`, and changes no other basis vector, so its
differential contribution is

\[
s_\alpha\longmapsto
\ell_\alpha\otimes\dot v_\alpha\pmod S,
\qquad s_\beta\longmapsto0\quad(\beta\ne\alpha).
\tag{5}
\]

Passing from affine representatives to projective tangent vectors
quotients out the variation in `C v_α`, which already maps to zero.
The kernel for this one factor is
`ell_α^{-1}(S∩F_α)/C v_α`, of dimension `d_α−1`. Its rank is
therefore `(u−1)−(d_α−1)=u−d_α`.

The images for different factors are in disjoint summands of
`Hom(S,T/S)`, because they can be evaluated separately on the basis
`s_1,…,s_q`. Consequently

\[
\boxed{\operatorname{rank}(d\Phi)
=\sum_{\alpha=1}^q(u-d_\alpha).}\tag{6}
\]

Every intersection contains the line `C s_α`. The usual dimension
inequality for two subspaces of `T` also gives

\[
d_\alpha\ge q+u-wu=u-c.
\]

Thus `d_α≥max(1,u−c)` and, at every point of `Ω`,

\[
\operatorname{rank}(d\Phi)\le q\min(u-1,c).\tag{7}
\]

Over `C`, the dimension of the image of a rational map equals its
generic differential rank. To prove (2), it remains to attain (7).
The following constructions also prove the more precise statement (3).

## 3. The range c≥u−1: all intersections can be lines

Here

\[
q\le wu-u+1=u(w-1)+1.\tag{8}
\]

Fix one label `β` and a basis `e_1,…,e_u` of `E`. Put `β` in the
first slot. That slot may contain at most `w` labels in total. Each
other slot may contain at most `w−1` labels. Their combined capacity
is exactly `u(w−1)+1`, so all `q` labels can be placed. Empty slots
are permitted. Give each label the coordinate vector of its slot.

If `L_h⊂V` is the span of the forms assigned to slot `h`, then

\[
S=\bigoplus_{h=1}^u L_h\otimes e_h.\tag{9}
\]

There are at most `w` forms in each slot, so the products are independent
and this point belongs to `Ω`. The form `ell_β` belongs to `L_1`.
For `h≥2`, at most `w−1` other labels occur in that slot; full spark,
applied after adjoining `β`, shows `ell_β∉L_h`. It follows directly
from the coordinate decomposition (9) that

\[
S\cap F_\beta=\mathbf C(\ell_\beta\otimes e_1).
\tag{10}
\]

On `Ω`, the condition `dim(S∩F_β)=1` is open: it is the condition
that the combined matrix spanning `S+F_β` have the maximal rank
`q+u−1`. The construction proves this open set is nonempty for every
fixed `β`. All these open sets lie in the **same irreducible** space
`Ω`, with the same fixed `ell` list. Their finite intersection is
nonempty. Hence all `d_α=1` simultaneously on a dense open subset.

Equation (6) then gives

\[
\operatorname{rank}(d\Phi)=q(u-1).
\tag{11}
\]

This proves (2) and (3) in the entire range `c≥u−1`, including
`q=1`, empty coordinate slots, and `u=1`.

## 4. The range 0≤c<u: every quotient direction is attainable

Fix one label `β`. Partition the `q=wu−c` labels into `c` slots
of size `w−1` and `u−c` slots of size `w`. Since `u−c≥1`, arrange
that `β` belongs to a slot of size `w`. Set each `v_α` equal to
the coordinate vector of its slot. Again the products are independent.

In (9), full slots have `L_h=V`; the other `c` slots have codimension
one. Therefore

\[
T/S\cong\bigoplus_{\text{deficient slots }h}(V/L_h)\otimes e_h.
\]

Since `β` belongs to no deficient slot, full spark implies
`ell_β∉L_h` for each such `h`. Thus the map

\[
F_\beta\longrightarrow T/S
\tag{12}
\]

is onto: the `E` coordinate in each deficient slot supplies that
one-dimensional quotient summand independently. Its kernel has
dimension `u−c`, so `d_β=u−c`.

Surjectivity in (12) is an open rank condition. Its nonempty open sets
for the finitely many labels again intersect in the same `Ω`.
Consequently every `d_α=u−c` simultaneously at a general point.
Equation (6) yields

\[
\operatorname{rank}(d\Phi)=qc=\dim\operatorname{Gr}(q,T).
\tag{13}
\]

This proves dominance, (2), and (3) in this range. If `c=0`, there are
no deficient slots, `T/S=0`, and this is the assertion that the unique
full-dimensional plane `S=T` is attained. There is no missing endpoint.

Conversely, if `c≥u`, (2) gives
`dim Z=q(u−1)<qc=dim Gr(q,T)`, so dominance is impossible.
This completes the asserted sharp dominance criterion.

## 5. Rational reconstruction in the range c≥u−1

In this range the preceding construction gives a nonempty open part
of `Z` where all intersections `S∩F_α` are one-dimensional.
Intersection with a fixed subspace varies algebraically on a constant
intersection-dimension locus, as one sees by taking kernels of a
constant-rank matrix. Thus on this open part there is a rational map

\[
\Psi:Z\dashrightarrow(\mathbf P(E))^q,
\qquad
S\longmapsto
\bigl[\ell_\alpha^{-1}(S\cap F_\alpha)\bigr]_{\alpha=1}^q,
\tag{14}
\]

where `ell_α:E→F_α` denotes the isomorphism `v↦ell_α⊗v`.

For every point of the dense open subset of `Ω` with all intersections
of dimension one, these recovered lines are exactly its original
`[v_α]`. Hence `Ψ∘Φ` is the identity there. Their products also span
`S`, so `Φ∘Ψ` is the identity on a dense subset of `Z`. Equivalently,
one may shrink the open part of `Z` by the nonvanishing of their
exterior product, ensuring the recovered tuple belongs to `Ω`.
This proves that `Φ` is birational onto `Z`.

The statement is stronger than a dimension count or generic finiteness:
the ordered intersection lines give an explicit rational inverse.
At `c=u−1`, Section 4 also gives `Z=Gr(q,T)`, so the same inverse
proves birationality onto the whole Grassmannian.

## 6. Exact description of the general fiber when c<u

Take the nonempty open set of the Grassmannian where

\[
\dim(S\cap F_\alpha)=u-c\quad\text{for every }\alpha.
\tag{15}
\]

It is nonempty by Section 4. The intersections there form vector
bundles of constant rank. Restrict further to the open set where their
multilinear exterior-product map

\[
\bigotimes_{\alpha=1}^q(S\cap F_\alpha)
\longrightarrow\bigwedge^q S
\tag{16}
\]

is nonzero. This further open set is nonempty, because at the actual
point constructed in Section 4 the independent products belong to
these intersections and have nonzero wedge. Nonzero multilinearity
ensures a pure tuple with nonzero wedge, so every `S` in this open
set is in the image of `Φ|Ω`.

For such an `S`, set

\[
E_\alpha(S)=\{v\in E:\ell_\alpha\otimes v\in S\}.
\]

Each space has dimension `u−c`. A tuple maps to `S` exactly when
each `[v_α]` lies in `P(E_α(S))` and the `q` products are independent.
Because they already lie in the `q`-dimensional space `S`, independence
is precisely the nonvanishing of their wedge. Therefore the fiber is
exactly

\[
\left\{([v_\alpha])\in\prod_{\alpha=1}^q\mathbf P(E_\alpha(S)):
\bigwedge_{\alpha=1}^q(\ell_\alpha\otimes v_\alpha)\ne0\right\}.
\tag{17}
\]

This is the stated nonempty open subset of a product of `q` projective
spaces of dimension `u−c−1`. In particular, it is irreducible and
rational, with dimension `q(u−c−1)`. The condition coupling these
otherwise independently chosen lines is exactly the one joint wedge
condition in (17).

At `c=u−1` the product consists of one point, consistent with the
rational inverse. At `c=0`, `S=T` and each `E_α(S)=E`; (17) is
exactly the original independence domain `Ω` over the one-point
Grassmannian.

## 7. Relation to the actual normal-chart proof

The theorem is a statement with a prescribed common first-factor list,
so it addresses the quantifier needed in the actual derivative
`D_{αj}=ell_α⊗v_{αj}`. With `u=w−1`, the dominance range is exactly
the missing upper strip used in the main `PROOF.md`. Below that strip
the image is a proper subvariety of the Grassmannian, although the
older direct row constructions can still attain the required total
differential rank. Thus this sharp dimension formula does not replace
those lower-strip constructions with an unjustified generic-plane
assumption.

This supplement does not assert that every special target plane has
the stated intersections or a nonempty fiber. All generic conclusions
are supplied by explicitly proved nonempty open conditions on the
fixed-list parameter spaces. It adds no claim that the full Friedland
conjecture or the unresolved `q>w(w−1)` normal-chart regime is solved.
