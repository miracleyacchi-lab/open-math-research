# Modulo-two triple head: a possible route (paper work, not Lean)

Let V have dimension 3, and use owner moments v_i=(1,x_i,x_i²).
For a cell (i,j) with two distinct owners, its one-dimensional quotient by
their arms is measured by
    l_ij(w)=x_i*x_j*w_0-(x_i+x_j)*w_1+w_2.
For a cell with one owner v_i (an exterior strip), the quotient has dimension 2.
All moment arguments here refer to the chart, not a postulated global rank.

## All external strips for q=3s+2 (paper)

For every exterior column separately, divide q owner rows into s triples
and two leftovers. The ordinary two-product chain handles each triple.
The two leftover cells have their respective distinct moments. Use a single
product with x supported equally on those two owner rows and y=e_j.
It supplies their diagonal copy of V and leaves precisely one scalar
quotient, measured by l_ij(w_i-w_j). Thus any outside row/column leaves one
residual. This uses 2s+1 genuine products per strip, with remaining added
cost ceil((d+f)/3).

Split the d+f outside rows/columns into groups of at most three (mixed groups
allowed). Use three marked owner coordinates 0,1,2 and assign distinct
leftover pairs {0,1},{0,2},{1,2} within each group. For each row/column of a
group, partition the remaining 3s owners arbitrarily into triples. Pick one
actual extra label x⊗y with x equal to a weighted head vector plus the sum
of the exterior rows in the group, and y likewise plus exterior columns.
Choose weights on head vectors so the three marked values are pairwise
different. All head-head and exterior-exterior support is known separately.
On the strip quotients the one added label gives the three values l_01,
l_02,l_12 times nonzero scalar differences. These functionals are linearly
independent: evaluate at v_2,v_1,v_0, respectively. The same argument handles
a final group of one or two outside rows/columns, with no parity issue.
The separate head and strip roundings cost at most one extra label; joint
handling is needed when the head has remainder two and d+f≡1 mod 3.

## q=6n+2 core from Bose deleting one vertex (paper)

An odd Bose head on q+1 decomposes ordered unequal pairs into opposed
transitive faces. Delete the vertex (colour 0,layer 0) and all incident
faces. The uncovered undirected graph is a perfect matching:
- the two remaining layer points of colour zero;
- (x,layer 0) -- (row 0 x,layer 1) for x≠0;
- (x,layer 2) -- (-x,layer 2) over ± pairs of the nonzero odd colours.
This covers all q vertices once: the row map is bijective and negation
has no nonzero fixed point. Each edge has both directions missing.
The old q+1 design used q(q+1)/3 exterior products, and q removed
directed faces each contributed one missing arc, since exactly two of
their arcs meet the deleted vertex. Thus retained cost is q(q−2)/3.

List the first orientation of every matching edge, then its reverse
in the same order. Split the list into consecutive groups of at most three.
Since the matching has ≥4 edges for n≥1, no group contains the two directions
of one edge. A genuine product supported on the outgoing and incoming
endpoints of the group produces precisely its selected arcs modulo the
already full head cells. The independence of the up-to-three l_ij follows
by ordering the owner valuations in adjacent endpoint pairs (2i,2i+1).
Their coefficient rows (4i²+2i,−4i−1,1) have nonzero Vandermonde
determinant on every three distinct matching edges. For width one or two
the same evaluation onto the available residuals works. Cost is exactly
ceil(q/3) after the retained Bose faces.

When d+f≡1 mod 3, leave the last exterior limb to couple with the final
two-arc group of the matching. For a column limb, append its exterior
coordinate to the y factor of that group's product. Let e1,e2 be the two
matching edges it represents. Choose the two leftover head rows for the
limb to be the source i of its e1 arc and a node k on a third matching
edge. Their x weights in that product are 1 and 0. The augmented quotient
of the three residual cells is controlled by l_e1,l_e2,l_i,k. These three
functions are independent: l_e1 and l_i,k are different monic quadratics
both vanishing at v_i, and l_e2 does not vanish at v_i. All added support
in the column other than its two leftover rows is already filled. The row
case is the transpose, using a target of e1. This simultaneously repairs
both fractional residues with no extra label.

## q=6n+5 from the ordinary Bose head and two extra owners (paper and calculation)

For every group (A,B,C) of three old vertices, and the two new vertices U,V,
the six (old,new) scalar quotients are handled by two genuine products.
Both use y=e_U+e_V; their x-vectors have weights (1,1,1) and three distinct
weights t_A,t_B,t_C. The kernel consists of pairs w,w' such that
w+t_i*w' lies in span v_i, because l_iU,l_iV are independent and span its
annihilator. The unique linear relation among the three w+t_i*w' has
no zero coefficient, whereas v_A,v_B,v_C are linearly independent.
Hence w=w'=0. Transposition handles the reverse six arcs at the
same cost of two. The only remaining two arcs are U→V and V→U.

Use a group of three old vertices jointly with both new vertices to handle
its 12 cross arcs plus both remaining ones with just five products. At
owner valuations 0,1,2,3,4, the script ModTwoFiveCert28.py replays an explicit nonzero minor,
determinant −4032, in the genuine 14×15 chart projected by l_ij. To couple
a last outside column when d+f≡1 (mod 3), add its coordinate to the y
factor of product zero and use the leftover pair (0,4). That extra strip's
projected row at product zero is l_04 times the difference of x weights;
the 15×15 determinant is −1728. For a row, add its coordinate to the x
factor of the same product, use the pair (0,3) and obtain determinant 864.

The head and strips thus have the exact common integer cost in both
q≡2 (mod 3) classes. In detail, with exterior axis lengths d,f> =0,
radial q labels supply the full head diagonal, the two moments on every
unequal head cell and one moment on every strip cell. The residual
dimension is q(q−1)+2q(d+f)+3df. The construction uses precisely its
ceiling divided by 3 in exterior labels, where the residue arguments
above make ceilings on the individual parts compatible. The total
local label cost is q+ceil((q(q−1)+2q(d+f)+3df)/3)=ceil((3ab−qL)/3).
Nothing is inferred from algebraic independence that has not been
proved; on each shared three-plane the same concrete products are used.
This discussion is paper-level, with only the fixed corner determinant
computationally replayed. It is not a Lean proof or an official result.

## Global q≡2 mod 3 rounding problem

Even a cost-exact triple chart automatically gives an unpadded global
witness using usual 2/3 balancing only when c≡0 or 2 (mod 3). For c≡1, two
pair groups cost 3p−2q=2 each, and cq≡2 (mod 3) permits exact rank slack
only one. All other congruent slack values are ≥4, and the same mixed
argument works then. If q−1 meets the local budget one can use its
already checked 1-mod-3 head instead. The sharp unresolved scenario for
this method is c≡1 (mod 3), q≡2 (mod 3), 3r−cq=1, and
3r+qL−3ab<L. A cost-exact four-plane correction or a mixed group spanning
all four final slices may resolve it. These are method-specific
obstructions, not failures of H3.
