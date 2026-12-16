# Projection from any point of a critical plateau

In RectangularH3.SubmissionWave32, Lift W a b c means that some t ≥ c
has the same critical rank and satisfies W a b t. If W produces actual
integer grids, lift_grid supplies such a grid at c, via complex projection
and the original (possibly smaller) grid bound. Under Strict a b c,
lift_iff_interval replaces the rank condition exactly by t ≤ floor(RL/E),
and lift_twice proves idempotence. The selector need not be monotone,
and the theorem applies to interior points as well as to endpoints.

internal_demo32 checks the concrete example (a,b,c) = (13,14,95):
Wide.Certified fails at 95 and at the plateau top 97 but holds at
96. Projection of that witness gives GridSpan 13 14 95 145. This is
an example of strengthening that particular gate, not a claim that
no other earlier H3 construction covered the same format.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early32PlateauCore.olean Early32PlateauCore.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
