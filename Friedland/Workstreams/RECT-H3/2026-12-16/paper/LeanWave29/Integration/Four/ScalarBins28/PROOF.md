# Residue paths instead of a polynomial-matrix interpolation recurrence

Scope: the scalar-bin interpolation step of EVEN_FOUR §3, independent of
the separate problem of realizing those rows by actual tangent directions.
The symbol m here denotes the number of interpolation rows per bin.

Let k columns of length l be cut consecutively into d bins of length m,
padding empty bins if necessary. Assume 0<m, l≤m, kl≤dm. A cell x=(p,r)
has absolute position a(x)=lp+r. Bin j meets column p iff some cell in
that column has floor(a/m)=j. Write h_j(p) for that indicator and
s_j=floor(jm/l).

The theorem produces distinct nonzero complex nodes t_i and vectors
z_i in ℂ^l so that the simultaneous equations

    Σ_(p,r) h_j(p) t_i^(p−s_j) z_i(r) v(p,r) = 0      (every i,j)

imply v=0. Every touched column has p≥s_j. Empty rows are allowed.
In fact the same vectors work on a nonempty polynomial open in t.

## Special fibre

Choose all m different m-th roots of unity u_i. Take z_i(r)=u_i^r and
t_i=u_i^l. These t_i need **not** be distinct in this step. Multiplying
row (j,i) by u_i^(l s_j) turns its coefficients into h_j(p) u_i^a(x).
Vandermonde interpolation on the distinct u_i now gives, for each bin
j and each residue a mod m, the sum of all entries of that residue
whose columns meet bin j. All these sums vanish (BinFourier28).

## Why entire split columns do not cause a rank defect

Suppose a cell is nonzero. Its own bin and residue equation requires
some other nonzero cell y of the same residue whose column touches
that bin. Direct an edge x→y to such a cell. The distance of their
positions is strictly below 2m, since one can move less than m inside
the bin and then less than l≤m inside a column. Thus the distance is
exactly m. If x lies left of y, the edge cannot be reversed: x and y
are in distinct ordered columns, and a reversal would place an entry
of the later column in the earlier bin and one of the earlier column
in the later bin, contradicting their order.

A finite nonempty support with every vertex admitting an outgoing edge
is impossible. Take the earliest vertex with a backward edge (one
exists at the last vertex). Its predecessor has no backward edge, so
must point right by m, reversing the first edge (BinPath28).

## Genuine interpolation nodes

The sample matrix is polynomial in the m nodes for the fixed z_i.
The special fibre proves its injectivity and hence a nonempty principal
open of injective samples. Intersect with the opens requiring pairwise
distinct, nonzero nodes (BinOpen28). The final nodes are therefore
admissible even when gcd(m,l)>1. This proof uses no rational-function
diagonal scaling, adjugate divisibility, or case analysis on remainders.
