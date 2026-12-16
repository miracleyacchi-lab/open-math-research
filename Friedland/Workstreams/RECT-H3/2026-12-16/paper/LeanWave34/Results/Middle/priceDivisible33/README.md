# Exact transposed division for arbitrary strict ranges

RectangularH3.Middle33.swapped_divisible_grid proves the actual
GridSpan a b c (expected a b c) for any Strict a b c whenever k>0,
k divides a and deficit a b c = a+(b−2)k. No upper bound on the first
or second axis or on k is imposed. all_even_swapped_second is the
specialization k=2. This is the reverse of the previously sorted
two-price orientation, using the same rank and grid bound.

The price inequality is proved by multiplying by k>0, cancelling Bc,
and applying the exact integer ceiling inequality E c ≤ R L. No
complex specialization or width-order assumption is silently changed.
Requires priceGate33.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early33Divisible.olean Early33Divisible.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
