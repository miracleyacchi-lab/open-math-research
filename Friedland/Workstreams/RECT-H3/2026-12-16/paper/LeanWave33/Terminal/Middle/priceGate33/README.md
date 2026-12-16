# Bidirectional sparse block costs

RectangularH3.Middle33.paid_grid completes a Paid certificate for
an arbitrary number R of labels with 2 ≤ a, c < R ≤ (a−1)b, and
exact total charge (a−1)b−R in width at most b. It never assumes a≤b.
tariff_grid applies the canonical quotient/remainder price split when
a ≥ 3. bidirectional_grid therefore tests both (a,b,c) and (b,a,c)
with the same original expected rank, without falsely permuting Strict.
The second orientation constructs literal factors and uses swap_first.
The result is closed under same-rank projection (lift_bidirectional).

swapped_example supplies GridSpan 14 15 114 170 with the first test
false and the other true. This is one verified example, not a claim
that every other proof route had missed it. Depends on WidePrices33,
plateauCore32 and their existing imports.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early33Prices.olean Early33Prices.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
