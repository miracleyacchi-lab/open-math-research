# All dimensions with E ≤ L+5

Unrestricted strict and inclusive rectangular grid theorems. The
fifth excess combines previous axis-four and binary scope theorems,
four exact plateaus, and rainbow_area from L=15 onward. The exact
residual equivalence leaves only Strict with L+5<deficit; not all H3.
Imports Early39FifthBands, Early39ThresholdPower, Early39Fourth,
BinaryScope5_9, BinaryScope6_8, BinaryScope6_9, BinaryScope7_7,
BinaryScope7_8, BinaryScope8_8, and PairComplete36.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early39Fifth.olean Early39Fifth.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
