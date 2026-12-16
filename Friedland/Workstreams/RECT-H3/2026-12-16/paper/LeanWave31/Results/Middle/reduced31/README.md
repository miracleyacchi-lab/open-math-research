# Carry-safe GF(5) kernel verifier for up to 48 combined labels

Namespace RectangularH3.OrbitFixed28.Five. In the original checker each
of three terms contributes a coefficient product of at most 4 × 4 and
an inverse digit bounded by 7; the bound 336 per label imposed a cap of
12 on the sum of prototype and anchor counts. Early31Reduced computes
the pair product modulo 5 before multiplying the packed inverse word.
This makes the bound 3 × 4 × 7 = 84 per label. Thus for s+f ≤ 48 all
digits are at most 4032 < 4096 and no carry can cross a 12-bit lane.

The 511 quotient-mask test remains mandatory; this is a soundness result
for accepted certificates, not an assertion that arbitrary witnesses
will pass. For inverse digits in 0..4 as emitted by the separate generator,
the stronger direct bound is 3 × 4 × 4 × 48 = 2304 < 5 × 511.

redIdentity in Early31ReducedSound (in the namespace above) reuses the original
character layout and actual tangent matrix, identifying a product reduced
modulo 5 with the original product over ZMod 5. The theorem redGood supplies
Anchor.Good when a ≤ n, s+f ≤ 48, the dimensions and cyclic order have the
declared NeZero instances, and the given degree has redAccepted = true.
It does not assert any degree has passed. Consequently this is a general
verifier extension, not 59 unconditional GridSpan proofs.

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Provide the earlier imports and their transitive dependencies on LEAN_PATH.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    for m in Early31Reduced Early31ReducedSound; do
      lean -M4600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit 1
    done

The two logs record successful elaboration, kernel checking and axiom
queries with the pinned direct imports. This is not a fresh independent
kernel replay of the transitive closure.
