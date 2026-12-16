# Full-period and genuine-tail assembly

After AxisSplitBlock compile AxisSplitGrid using Lean 4.33.1,
matching mathlib and prior research imports on LEAN_PATH:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o AxisSplitGrid.olean AxisSplitGrid.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v AxisSplitGrid

M, conditional gate: AxisGraph.Split.strict_overlap proves the actual
critical GridSpan for strict formats with d≥3, q≥2, E=L+d=(q+1)d+s,
0<h, h*s=d*u and h*(q+1)+u+choose(h*s,s)≤R+1. It requires genuine
Overlap data with q+1 private labels per row at h rows and u pivots,
and for j=(R-c)%h, v=floor(j*u/h)>0 additionally at j rows and v
pivots. No test for any other prefix is required. The v=0 tail is
automatic. Full periods plus the actual tail attain the exact floor
budget and feed real simultaneous Gale assembly followed by the
integer grid transfer. In particular this is not an unconditional
new parameter range until the overlap premises are instantiated.

C: Per-module leanchecker replay against imports, not a fresh external
replay. DEPENDENCIES.json records source SHA256 and recursive digest:
SHA256 of source hex digest and research-child digest strings in order,
each with a trailing newline.
