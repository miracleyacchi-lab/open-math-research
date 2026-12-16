# Two-strip arbitrary rounding construction

At R+2d=(d+1)b the first strip has width dj. To spend q+s
owners over a height q, set m=min(q-s,sj), n=q-s-m. Both
integer errors therefore land in a single slab. No division by b.
The geometric proof, not just the count, uses Poles.excess_band,
marked_layer, and realized_nat_split. Imports Early37RibbonCell.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early37DoubleCore.olean Early37DoubleCore.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
