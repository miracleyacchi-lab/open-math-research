# A guaranteed critical plateau for every small first-axis divisor

Let 4 ≤ a ≤ b and let k ≥ 2 divide a, with k² ≤ a. Set
d = a + (b−2)k, r = ab−d and c = floor(r(a+b−2)/d).
Then c is strictly admissible and its expected rank is exactly r.
Theorem RectangularH3.Middle33.grid_for_all_small_divisors33 produces
GridSpan a b c r for every such a,b,k. There is no separate condition
on c, deficit, rounding or slack. The key nonemptiness bound d² ≤ abL
uses an exact nonnegative square. This is a uniform constructive family,
not closure of the complementary ranks. Requires priceDivisible33.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early33Band.olean Early33Band.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
