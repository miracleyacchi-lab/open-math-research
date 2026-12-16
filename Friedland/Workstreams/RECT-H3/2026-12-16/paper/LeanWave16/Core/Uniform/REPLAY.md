# Balanced palettes without a row bound (Wave 16)

After AxisRationalGrid compile AxisUniformSlots then AxisUniformGrid
with Lean 4.33.1 and mathlib, prior modules on LEAN_PATH:

    lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean
    LEAN_NUM_THREADS=1 lake env leanchecker -v N

M: For every strict format with E=L+d, d=g*h, k+1=g*u,
L=k*(d+1)+1, g≥2, h,u≥1, E≤g*b, AxisGraph.strict_uniform
proves the official grid conclusion. In particular E≤3b suffices
for the width condition when g≥3. This branch allows arbitrarily
large h at fixed k. Its last packet may have no marked representative
for some colours, or even zero rows and zero marks. Physical centre
columns are installed independently of the operational marking.
The row budget h+u+1≤k of the rational gate is not required here.

C: Per-module leanchecker replays against the imported environment.
Not a fresh external replay of every transitive dependency.
DEPENDENCIES.json records source SHA256 and recursive digest: SHA256
of the source hex digest followed in order by research-child digest
strings, each with a trailing newline.
O: does not supply all strict parameters or all of smallDeficit.
