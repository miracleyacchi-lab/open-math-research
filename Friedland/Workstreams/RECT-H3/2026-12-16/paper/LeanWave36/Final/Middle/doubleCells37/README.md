# All rational cell widths q up to L

For d=a-2≥5, b≥d+2 and R+2d=(d+1)b, cell proves Fits at
all 0≤q≤b+d, 0≤s≤min(d,q), qd≤s(b+d). If b>a, a multiple
of d can be selected so both slabs have enough width. At b=a the
maximal height uses a 3 and d-1 split. At remaining large heights
one removes a true 2-by-3 owner cell by strong induction.
No divisibility or parity remains. Imports Early37DoubleCore.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early37DoubleCells.olean Early37DoubleCells.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
