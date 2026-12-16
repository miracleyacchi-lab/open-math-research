# General rank-plateau extension of the directed residual

RectangularH3.SubmissionWave32.official_directed_plateau32 proves that
H3Exact is equivalent to the original SmallRefined21 and the three
minimal predicates at Plain32. The gate tries both Wide constructions,
the directed selector and existing Steiner gates at every later point
of the same plateau. No short witness is assumed and the residual
predicates are not discharged. official_with_plateau32 accepts any
additional sound pointwise grid lemma and any independent short
equivalence. Requires plateauCore32 and DoubleResidual31.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early32Lift.olean Early32Lift.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
