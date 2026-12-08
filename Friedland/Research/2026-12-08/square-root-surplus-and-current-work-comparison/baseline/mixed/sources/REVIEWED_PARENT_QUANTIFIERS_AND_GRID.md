# From the actual tangent span to the assigned bounded square parent

2026-12-08 JST. This note records the exact bridge used by the new tail
theorems. It does not alter the assigned parent or infer it from a weaker
surplus statement. All tensor spaces are over the complex numbers.

The pinned parent source has Git blob
`bc73a94c5ea4f7cc354ad490763be63b21276e26`; an unchanged copy is supplied
as `sources/ASSIGNED_PARENT_CONTEXT.lean`. The relevant statement is its H2,
corresponding to
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.

## 1. Definitions

For positive integers a,m,r and actual factors
`x_t in C^a`, `y_t,z_t in C^m`, define the linear tangent map

\[
\begin{aligned}
\mathcal T_{x,y,z}:\bigoplus_{t=1}^r
(\mathbb C^a\oplus\mathbb C^m\oplus\mathbb C^m)
&\longrightarrow\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m,\\
(u_t,v_t,w_t)_t&\longmapsto
\sum_t(u_t\otimes y_t\otimes z_t+
x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t).
\end{aligned}
\tag{1}
\]

`Spans(a,m,m,r)` means that some actual factors make (1) surjective.
Its dual is injective precisely when the only trilinear form annihilating
all three tangent arms at every marked point is zero. This is the conormal
formulation used in the head/core proofs.

The critical count and ambient dimension are

\[
r=R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad N=am^2.
\tag{2}
\]

The denominator is the dimension of the tangent space at a nonzero
rank-one tensor: the three arms share two radial redundancies.
Friedland's Theorem 3.4 identifies the least point count with a surjective
tangent map with the generic tensor rank; Corollary 3.7 gives the lower
bound in (2). The square specialization of his Conjecture 5.1 is the
target generic-rank formula.

Primary source: Shmuel Friedland, *On the generic and typical ranks of
3-tensors*, arXiv:0805.3777v5, Theorem 3.4, Corollary 3.7, Conjecture 5.1,
<https://arxiv.org/pdf/0805.3777v5>.

## 2. The finite-grid witness follows from the original matrix

Suppose some complex actual factors make (1) surjective. Its coordinate
matrix has N rows and `r(a+2m)` columns. Select a nonzero N-square minor.
Every matrix entry is either zero or a product of two original factor
coordinates. Consequently its determinant is a nonzero polynomial P in
the original factor coordinates of total degree at most `2N`. Its degree
in each variable is also at most `2N`.

A polynomial whose degree in each variable is at most d cannot vanish
on all of `{0,1,...,d}^L` unless it is zero. Proof is by induction on L:
for each fixed choice of the first `L-1` variables, a univariate polynomial
of degree at most d has d+1 roots, so all its coefficients vanish on the
smaller grid; induction then kills every coefficient polynomial.

Apply this elementary lemma with `d=2N`. Some original factor tuple with
every coordinate in `{0,1,...,2N}` makes P nonzero. At this tuple (1)
remains surjective. These bounded coordinates are chosen once for the
format `(a,m)`, before choosing any tensor T. Therefore

\[
\exists x,y,z\text{ with coordinates in }\operatorname{Fin}(2N+1),
\quad\forall T,\quad\exists u,v,w:
\mathcal T_{x,y,z}(u,v,w)=T.
\tag{3}
\]

This is exactly the order of the existential and universal quantifiers in
the pinned parent. It is stronger than allowing the original factors
`x,y,z` to depend on T. The vectors `u,v,w` in (3) may depend on T, as the
parent permits. No finite-grid exhaustive search is necessary for this
existence argument.

## 3. Scope of this continuation

The new tail theorems prove `Spans` at the exact count (2), using actual
shared mixed points, literal head equations, and nonempty open
intersections. Section 2 then proves the bounded witness statement (3)
in those stated ranges. No extra marked point is deleted from an
overlarge witness to reach the critical count.

The parent also imposes `3<=a<=m`, the critical-range inequality,
the exclusion of odd square widths at a=3, a!=5, a!=6, and `(a,m)!=(7,8)`.
All new unbounded theorems have odd a>=13 or a>=49 and widths much larger
than a; their numerical range is compatible with those hypotheses.
This does not establish the parent's remaining smaller widths for
unbounded a. It also does not assert a Lean kernel proof of (1)--(3).

The project retains separate earlier results for even first dimensions
and the previously closed small odd dimensions. Those results have not
been silently replaced by the present tail theorem or relabeled as new.
