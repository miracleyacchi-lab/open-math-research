# Exterior remainders

Retain the exact head triangle design t=3s+1 and let a=t+3d+p, b=t+3f+q. Partition the d and f bands of three by the previous strip construction. For each of the remaining p or q rows/columns, pair its marked head cells in s groups of three after omitting one specified head. Each 3-cell chain costs two additional genuine labels; the final omitted cell of this row/column costs one. The exterior rectangle consists of literal product cells. The construction takes n*t owner labels, and still uses the single shared-parameter nonempty-open argument.

The exact count now satisfies 3(N+t)+tL = 3ab+(p+q). Thus grid_expanded uses the explicit condition 3ab+p+q≤3r+tL. If p+q≤2, integer integrality gives 3(N+t)≤3r+(p+q)<3(r+1), so no stronger budget than 3ab≤3r+tL is necessary. grid_expanded_le_two proves precisely this claim. This does not silently drop the extra condition when p+q>2.

The binary projective adapters allow head t=2^(2k+3)−1 at any widths a,b≥t: use p=(a−t)%3 and q=(b−t)%3. Both adapters allow c≤3*n by projecting the genuine witness at fixed rank, not by assuming the projected rank equals a different expected rank. The literal sets of rank-one witnesses are the same objects quantified by GridSpan.
