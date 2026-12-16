# Exact odd tail

Partition the third axis into n two-dimensional coordinate planes and one final single-coordinate plane. Give each of the first n planes t distinct owners and the last plane s distinct owners, all owner labels disjoint. This is possible by n*t+s≤r. For each plane the remaining labels are separately available as exterior products.

If t is odd the old rectangular pencil layout fits precisely within the stated pair budget: its exterior count N satisfies 2(N+t)+tL=2ab+k, where k∈{0,1} is the parity bit of b−a. The integer inequalities imply N≤r−t. If t is even, write t=2u; there are no leftover marked rows or columns on either exterior strip. Pair each of the u pairs of heads directly. The two distinct marked vectors in each pair and their coupled exterior product yield both full cells. With x=a−2u, y=b−2u, the exact exterior count is N=xy+uy+xu, and 2(N+t)+tL=2ab. Within the head block off-diagonal cells use two distinct owner directions, and diagonal cells use a full third arm. Exterior/exterior cells use their ordinary products.

In the last plane the one-dimensional third vector of each owner is 1. The marked cross of the s rows and s columns is filled by first/second arms. The remaining (a−s)(b−s) cells are filled by ordinary exterior third arms, so precisely the assumed budget suffices.

PencilHeteroLocal realizes these specialization maps as surjective polynomial matrices on the common first/second-factor parameter space. Their different row/column index types and owner cardinalities pose no problem: PencilHeteroGlue applies the shared nonempty-open theorem to the finite family, using the dependent sum of owners and axes. The first two kinds of columns are the literal marked first/second arms; the last kind is the literal third arm, including for other planes' labels. Extension by zero on the chosen block maps these columns into the global tangent subspace, and summing all planes gives the whole space. The previously verified grid interpolation theorem yields the exact grid.

This solves one sufficient region. Whether any outside parameter is settled by another method is not inferred from this construction, and complete H3 is not claimed.
