# Genuine single-pivot periods with multiple tests per row

Compile AxisSplitFan then AxisSplitCover then AxisSplitOne after
Wave17 splitlocal, using Lean 4.33.1 and matching mathlib:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v N

M: For strict formats with E=L+d, d≥3, q≥3, 2≤s≤q+1, d=j*s,
L=d*q+s and j*(q+1)+choose(d,s)≤R, AxisGraph.Split.strict_one
proves the bounded integer grid at the exact critical rank. No
auxiliary genericity, row divisibility of R-c, extra width or
ceiling-slack premise is imposed. The former simultaneous width
(q+1)*j+1≤b and row-count j+2≤q guards are not needed under this
pool criterion. One common palette on q+1−s+d+1 marks supports
j groups, each of q+1−s common and s private labels, plus a pivot.
For each private label, replacing that mark by the pivot keeps the
common core and tests its coordinate; these exhaust all d nonpivot
directions. The resulting actual overlapping witness is transported
to R labels, disjointized and assembled via Wave17 strict_overlap.
C: Per-module leanchecker replay against imports; not an external
fresh replay of the whole closure. DEPENDENCIES.json records source
SHA256 and recursive digest: SHA256 of source hex digest and research-
child digest strings in order, each with a trailing newline.
O: This theorem is unconditional within the indicated integer gate,
not all small-deficit or all strict H3.
