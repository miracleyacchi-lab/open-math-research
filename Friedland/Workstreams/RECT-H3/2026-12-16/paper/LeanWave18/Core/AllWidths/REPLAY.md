# Removing the entire width guard in the single-pivot rational theorem

Compile AxisSplitWidth after AxisSplitOne with Lean 4.33.1 and mathlib:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o AxisSplitWidth.olean AxisSplitWidth.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v AxisSplitWidth

M: AxisGraph.Split.strict_fraction_all_widths removes the final
(q+1)*h+1≤b hypothesis from Wave15 strict_fraction. The exact
remaining hypotheses are Strict, E=L+d, d=g*h, L=d*q+g, g,h≥2,
q≥h+2, g≤q+1. If the width bound fails then g=2 and h+3≤a.
AxisGraph.Split.strict_two proves the grid independently throughout
E=L+d, L=d*q+2, d=2*h, h≥2, q≥3, h+3≤a by proving the slot and
binomial-pool bounds and invoking the actual disjointized chart.
No width or q≥h+2 restriction is used by strict_two.
C: Per-module leanchecker replay against imports, not fresh external
replay. DEPENDENCIES.json lists source SHA256 and recursive digest:
SHA256 of source hex digest and research-child digest strings in order,
each with a trailing newline.
O: The hypotheses above are not asserted for all remaining strict
formats.
