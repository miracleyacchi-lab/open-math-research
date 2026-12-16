# Multirow rational packing (Wave 16)

Compile AxisRationalProfile and AxisRationalGrid after the Wave15
AxisFractionGrid dependency packet with Lean 4.33.1 and mathlib:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v N

The logs report axioms and per-module replay against the imports,
not a fresh external replay of all dependencies.

M: AxisGraph.strict_rational for strict formats with E=L+d,
d=g*h, L=d*q+g*u, g,h≥2, 1≤u, h+u+1≤q, g*u≤q+1,
(q+1)*h+u≤b. No assumption on c or the slack besides strict H3.
The u=1 restriction is removed. A last period of j<h rows uses
j*(q+1)+floor(j*u/h) labels, with its own assigned true slots if
the floor is positive. If zero, use j ordinary direct blocks.
The new unrestricted-grid conclusion follows through the same
literal normal, actual Gale-kernel and bounded-grid bridge.
O: other parameters still require separate proofs.

DEPENDENCIES.json records per-file source SHA256 and recursive digest:
SHA256 of the source hex digest followed in order by all research-child
digest strings, each with a trailing newline.
