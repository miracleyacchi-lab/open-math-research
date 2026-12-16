# Actual Gale disjointization, one split per step

Compile AxisSplitRows, AxisSplitQuotient, AxisSplitActual,
AxisSplitLabels, AxisSplitBlock after splitrank and the Wave16
pivot packet; Lean 4.33.1, mathlib and prior imports on LEAN_PATH:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v N

M: Fix a,b,R,d≥0 with 4≤a≤b and ab=R+L+d. Let m private
positions per row, h rows and u pivot labels satisfy
L+d=m*d+s and h*m+u+choose(h*s,s)≤R+1. Assume a genuine
overlapping Gale witness (Good) whose private label map is
injective on each row and avoids the distinct pivots.
AxisGraph.Split.disjointize gives disjoint physical labels with
the same row/pivot coefficients. AxisGraph.Split.block gives a
Block for any prescribed injection of h*m+u marks.

A split fixes all pivot labels and every label except one repeated
mark. All assignments of that mark to currently free labels are
available simultaneously by generic_gale, generic_anchor and
generic_radial. In the common pivot space NormalList, quotienting
a row by its true private normal sum costs at most s dimensions:
private directness follows from the Gale witness and each actual
normal has dimension at least d. Split.separate changes exactly one
row to a different assignment while preserving the zero cut. The
number of distinct labels strictly increases. A witness maximizing
this number therefore has no repeats.

C: Per-module leanchecker replay against imports. DEPENDENCIES.json
records source SHA256 and recursive digest: SHA256 of source hex
digest and research-child digest strings in order, each with a
trailing newline. Not full external revalidation.
O: constructing the initial overlapping witness for all parameters
and crossing the numerical size condition are separate tasks.
