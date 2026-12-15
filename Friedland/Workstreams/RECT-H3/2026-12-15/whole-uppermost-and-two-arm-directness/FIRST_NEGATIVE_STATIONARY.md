# Exact two-arm interpolation throughout the first negative band

**M, local-Gale branch closure.** In strict rectangular H3 put
\[
 L=a+b-2,\qquad r=\left\lceil\frac{abc}{L+c}\right\rceil,\qquad
 E=ab-r,\qquad \sigma=rL-cE,\qquad E=2L+1.
\]
For generic actual marked triples over \(\mathbb C\), each of the two
lists of stationary spaces below is in direct sum:
\[
 x_i\otimes(B\otimes z_i+y_i\otimes C),
 \qquad
 (A\otimes z_i+x_i\otimes C)\text{ in the fixed }y_i\text{ slice}.
\]
In particular every genuine nonzero tangent dependence has a nonzero
projective first velocity somewhere and a nonzero projective second
velocity somewhere. By the contact-lift theorem and label symmetry,
a hypothetical generic defect at this layer has both projections of
every \(J_i\) nonzero, independent of Gale rank or aspect. The
pure-first and pure-second contact branches are excluded. This is
not the complete mixed-branch exclusion.

## Critical arithmetic and the actual grid

Put \(\kappa=r-2c\). The relations \(r=(a-2)b-(2a-3)\),
\(0\le\sigma<L+c\), and \(E\kappa=r+2\sigma\) give
\[
             1\le\kappa\le a-2.
\]
Indeed \(\kappa>0\) and \(r+2\sigma<2r+2L\) since \(2c<r\);
also \(r<(a-2)L\), so \(2r+2L<(a-1)(2L+1)\).

Work first with fixed factor dimension \(n=a\), physical row
count \(m=b\) on the second axis, and \(c\) columns on the third axis.
Assign the \(2c\) initial labels to coordinate pairs as edges of a
simple bipartite graph: in each column use the next two entries of
the repeated cyclic list of the \(m\) rows, starting just after
the preceding column's entries. The two endpoints in a column
are distinct (since \(m\ge4\)), and row degrees differ by at most one.
The sum of row deficits from degree \(n-2\) is
\[
          F=(n-2)m-2c=2n-3+\kappa.
\]
In this first orientation \(0<F<3b\), so each degree is at most
\(n-2\) and each deficit is at most 3 by balance. There are at least
\(\lceil F/3\rceil\ge\kappa\) deficient rows, since
\(F=2a-3+\kappa\ge3\kappa\). Choose \(\kappa\) distinct such
rows. Put one extra label in each of them with that coordinate
second factor and an arbitrary free third vector \(z_\ell\).
Take all \(r=2c+\kappa\) first factors full spark in dimension \(n\).
This means any at most \(n\) selected first vectors are independent
and is possible (e.g. Vandermonde).

## Independent actual row tests

In each cell of the old grid the first-axis vectors contributed by
the old stationary spaces are exactly the old edge labels on its
row or column. If the row degree is \(d_y\), their number is
\(d_y+2-\mathbf1_{\mathrm{edge}}\le n\), and they are independent.
Coordinate second and third marks let one treat the old cell
spaces separately. Each stationary space has one vector per cell
on its row or column, with the own radial counted once rather
than twice. Thus the old stationary spaces are in direct sum.

Modulo their span, a high row (\(d_y=n-2\)) has residual dimension
one in each edge cell and zero elsewhere. Every lower row has
a nonzero residual in all \(c\) cells; if its degree is \(n-3\),
the residual dimensions are one off the edges and two at edges.
Every extra label has a full \(c\)-dimensional third-varying arm
in its chosen deficient row after this quotient: its first
vector is outside the old span independently in every cell by
full spark, as the old span there has dimension at most \(n-1\).
These third arms have distinct row supports, hence are direct.

Quotient these extra third arms. In a row with an extra label
and degree \(n-3\), exactly the \(n-3\) edge cells remain nonzero.
If its degree is at most \(n-4\), all \(c\) cells remain nonzero
(the old residual dimension was at least two). No other row changes.
In a row without its own extra label the remaining extra scalar
second velocities have \(\kappa\) coordinates, and in a row with
its own extra label they have \(\kappa-1\), because the own radial
was counted in that label's third arm. All rows have at least
this many available cells: high rows have \(n-2\), extra rows of
degree \(n-3\) have \(n-3\), and all other eligible rows have \(c\).
Here \(\kappa\le a-2\le n-2\) and \(c>\kappa\).

In each row choose distinct cells for this many tests. Every
relevant extra first vector has nonzero projection to each chosen
cell quotient: the old first vectors, and the first vector of
the row's own extra label when there is one, still have combined
span of dimension at most \(n-1\). This is exactly what a
nonzero cell quotient means, and full spark shows that each of
the other first vectors survives. Choose one linear functional
on each quotient nonzero on all these finitely many projected
vectors. The matrix of tests on the remaining second-velocity
scalars has entries \(u_{\ell,j}(z_\ell)_j\) with \(u_{\ell,j}\ne0\).
Its determinant has a unique nonzero diagonal monomial, since
the selected column indices \(j\) are distinct and the entries
of the various \(z_\ell\)'s are independent parameters. Thus
each row rank condition is a nonempty open in the common space
of the free \(z_\ell\)'s, and they hold simultaneously. This
completes the directness proof for actual stationary-first
spaces. It is then generic by the existence of a nonzero minor
(e.g. in projective coordinate charts removing one copy of the
own radial). In particular no arbitrary contact directions or
normal planes were chosen as if independent.

## Transpose and contact consequence

For the second-stationary statement transpose the first two axes:
\(n=b,\ m=a\). All estimates still hold; the only place that
used \(n=a\) was the count of available deficient rows. Now
\(F=2b-3+\kappa>a\), so the balanced degree distribution has
every row deficient. There are enough because
\(\kappa\le a-2<m\). The same cell proof gives directness.
The two generic conditions are nonempty opens in the same
irreducible triple configuration space, so hold simultaneously.

A true tangent dependence with zero projective first velocities
has all its contributions from the first stationary list, so by
directness it is the zero dependence (use the usual projective
pair charts and one full third arm, counting the own radial
only once). The second case is identical; when transposing,
the first/second projective charts merely change by their
own radial representatives. At a generic hypothetical defect
there is a nonzero true dependence of dimension \(\nu+\sigma>0\);
its pair velocities belong individually to the common contact
radicals \(J_i\) by the contact-lift theorem. Symmetry on the
irreducible generic incidence implies the projection dimensions
of each \(J_i\) agree across labels. Thus neither projection can
be zero at any label.

**Dependencies:** Current pinned source readback
\(\texttt{f9bcfd149438e4f40b4ae7115c6b2489c68099ec}\),
Friedland/Workstreams/RECT-H3/2026-12-15/uniform-high-rank-contact/LIFTS.md
(contact lift and true dependence space).
**O:** Mixed \(J_i\) with both projections nonzero, including
potential high-rank noncontained supports, are not excluded by
this result. No finite rank test or Lean assertion.


## Optional intrinsic statement beyond the first negative band

The same construction applies to any number \(r\) of marked triples
in strict \(4\le a\le b<c\) as long as
\[
                r\le (a-2)b,\qquad r\le 2c+a-2.
\]
If \(r\le2c\) use the first \(r\) cyclic endpoints, one last column
possibly receiving a single edge. All columns have degree at most
two and all rows degree at most \(n-2\) in either orientation by
\(r\le(n-2)m\). The original cell directness then suffices with no
extras. If \(r>2c\), let \(\kappa=r-2c\le a-2\).
In either orientation \(F=(n-2)m-2c\ge\kappa\).
The cyclic balance means there are exactly \(\min(m,F)\) deficient
rows: if \(F<m\), \(F\) rows have deficit one, and if \(F\ge m\)
every row has positive deficit. Thus the required extras exist
and every subsequent test applies verbatim.

At critical rank \(2b\le E\le 2L+1\) is sufficient: \(r\le(a-2)b\)
is immediate, and strict criticality gives
\[
 c>\frac{(r-1)L}{E+1},\qquad
 r-2c<1+\frac{(r-1)(E+1-2L)}{E+1}.
\]
For \(E\le2L-1\) the right side is at most 1. For \(E=2L\)
or \(2L+1\) it is less than \(a-1\) since \(r<(a-2)L\).
Thus \(r-2c\le a-2\) in all cases.
