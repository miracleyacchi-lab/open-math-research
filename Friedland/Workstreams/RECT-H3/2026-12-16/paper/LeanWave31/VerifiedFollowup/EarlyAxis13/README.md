# Unconditional early axis 13

The Lean theorem RectangularH3.Middle29.Early.thirteen_early_grid covers
a = 13, 13 ≤ b ≤ 64, b < c ≤ b+15, with the original Strict conditions,
and the original critical rank and grid bound. Of 780 such formats, 158
use fast tests and 620 have typed split derivations. The two remaining
literal terms use independent, checked mixed-radix GF(2) character proofs
for (13,18,30) and (13,24,26). The proof decodes the two concrete keys with
b ≤ 64, not by assumption. It does not cover b > 64 or the rest of c.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile the prior early21plus, binary13_18_30 and binary13_24_26 packets,
then make those objects and their dependencies available on LEAN_PATH.

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early29Thirteen.olean Early29Thirteen.lean

The included log records kernel checking and the axiom audit with imports,
not a full independent replay of all transitive dependencies.
