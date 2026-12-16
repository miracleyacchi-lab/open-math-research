# Critical fractional packing supplement

Build AxisFractionProfile then AxisFractionGrid after the AxisGraph,
AxisFree, AxisMulti packets using the same Lean 4.33.1 command:
lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean.
The logs contain standard axiom reports. Dependency hashing is as for
the graph packet.

M: AxisGraph.strict_fraction proves critical GridSpan for strict H3
whenever E=L+d, d=g*h, L=d*q+g, g,h≥2, q≥h+2, g≤q+1,
and (q+1)h+1≤b. Full h-row packets use (q+1)h+1 labels, one more
than h independent single rows. Leftover relation rows are handled
by single groups. No assumption on slack, parity, local rank or
general position is needed in this region.
O: not a proof of all strict formats or official kernel acceptance.
