# Signed-off simplification of the two-slice plateau gate

RectangularH3.SubmissionWave32.lift_pair_iff32 proves that, under
Strict a b c, the union of Wide.Certified and Wide.OddCertified
is already closed under any same-rank downward projection in c.
When a projected tail has odd length, using the same q owners for
the last plane works by the single_cost identity. The transposed
orientations use project_second32. No plateau scan is needed for
this family. trim_pair32 lets the search over all other gates proceed
separately, without assuming any of them monotone.

Thus the even-only demonstration in plateauCore32 does not by itself
represent an improvement over the union with the odd gate.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early32Pair.olean Early32Pair.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
