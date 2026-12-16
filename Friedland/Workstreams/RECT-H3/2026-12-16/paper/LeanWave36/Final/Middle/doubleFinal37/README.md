# Entire E=b+2(a-2) layer with no parity or width gate

Double.exact_layer proves the original critical integer grid
witness for every strict a≥7, a≤b<c and E=b+2(a-2). This removes
the b-even premise of the k=2 divisible layer route. It does not
assume zero slack, c divisible by a denominator, or b>a.

The stronger Double.grid is valid at any c satisfying volume for
R+2d=(d+1)b with d=a-2. Split c into copies of L=b+d, each paid
L+d, and one remainder u<L. The proof constructs the final charge
u+s with s≤min(u,d), ud≤sL, within the available owner budget.
Double.cell realizes each piece at the same total label count R,
so the proof gives actual complex tangents and the original bounded
integer grid. Not a proof of the other deficit layers.
Imports Early37DoubleCells.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early37DoubleFinal.olean Early37DoubleFinal.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
