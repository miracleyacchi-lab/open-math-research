# Independent review of the parent quantifiers and bounded grid

2026-12-08 JST. The written bridge and the pinned Lean proposition were
read directly.

**Reviewed source:** next_round/root/PARENT_QUANTIFIERS_AND_GRID.md  
**SHA256:** a50e7b5fb6c4b9268a542b2db368198213a7465256b40c6e029ec1be5f92c2b4  
**Pinned parent:** ASSIGNED_PARENT_CONTEXT.lean, Git blob
bc73a94c5ea4f7cc354ad490763be63b21276e26, SHA256
93e0d7f48cf6cade05e5e7b0f1deb5df604fd31a25dabc2a75af9755299b525b.  
**Verdict:** PASS. No correction is requested.

## 1. The map agrees with H2

For \(N=am^2\), the actual linear tangent map sends the \(r\) triples of
free vectors \((u_t,v_t,w_t)\) to
\[
\sum_{t=1}^r
\left(u_t\otimes y_t\otimes z_t+
x_t\otimes v_t\otimes z_t+
x_t\otimes y_t\otimes w_t\right).
\]
In coordinates these are exactly the three summands in the pinned H2.
The parent allows the free vectors to depend on \(T\). It requires the
original \(x,y,z\) to be chosen before \(T\); the written argument respects
that order.

The parent count is
\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]
The assumptions \(3\le a\le m\) ensure a positive denominator, so the
natural-number expression in H2 agrees with the displayed integer ceiling.

## 2. The original matrix gives the stated degree bound

Surjectivity of the original tangent map gives a nonzero \(N\)-square minor
of its \(N\)-by-\(r(a+2m)\) coordinate matrix. Each entry is zero or a
product of two original factor coordinates. Every determinant term
therefore has degree \(2N\), unless it vanishes, and the determinant is a
nonzero polynomial of total degree at most \(2N\). In particular its
degree in each variable is at most \(2N\).

The minor is taken from the **original** matrix. Denominators or higher
degrees introduced by intermediate head/core elimination do not enter this
bound. Its nonvanishing at one actual complex tuple proves that it is a
nonzero polynomial in the original independent coordinate variables.

The elementary product-grid argument is valid over \(\mathbb C\): the
\(2N+1\) integers \(0,\ldots,2N\) are distinct, and repeated use of the
univariate root bound shows that a polynomial with every individual degree
at most \(2N\) cannot vanish on their entire Cartesian power.

Thus a tuple on that grid keeps the same original minor nonzero. Its
coordinates correspond exactly to elements of \(\operatorname{Fin}(2N+1)\),
with the natural-number values cast into \(\mathbb C\) as in H2. H2 does
not require every factor vector to be nonzero, so no additional restriction
on the grid witness is missing.

## 3. Quantifiers are in the required order

The proof first fixes a nonzero original minor for the format \((a,m)\),
and then fixes a grid point at which it is nonzero. It does not mention a
target tensor when making either choice. At this fixed tuple the linear
map is onto, and hence every tensor \(T\) has a preimage. Therefore the
result is precisely
\[
\exists x\,\exists y\,\exists z\quad
\forall T\quad\exists u\,\exists v\,\exists w
\]
with the coordinate bounds and point count required by H2.

This is not an assertion that every tensor is a sum of \(r\) rank-one
tensors with adjustable factors. The vectors on the right form a linear
tangent expression with the original factors fixed. The written source
does not conflate this proposition with a maximal tensor-rank statement.

## 4. Generic rank citation and scope

I independently checked the primary PDF
[Friedland, arXiv:0805.3777v5](https://arxiv.org/pdf/0805.3777v5).
Theorem 3.4 uses the least point count for which the displayed tangent
tensors span the ambient tensor space to characterize generic rank.
Corollary 3.7 supplies the stated dimension lower bound. Conjecture 5.1
contains the corresponding ceiling prediction and the odd-width
first-dimension-three exception. These are the references used by the
written bridge.

The bridge itself is valid whenever actual spanning has been established
at the exact ceiling count. It does not delete points from a larger
witness and does not establish the separate arithmetic needed to identify
that count. The new tail ranges described by the parent have \(a\ne3,5,6,7\)
and \(m\ge a\), so the excluded small formats do not create an additional
quantifier issue.

No Lean compiler or kernel execution was performed in this review. The
remaining unbounded range in H2 stays separate from the ranges where
actual spanning has been proved.
