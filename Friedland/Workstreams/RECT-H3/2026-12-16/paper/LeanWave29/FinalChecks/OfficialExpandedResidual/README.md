# Eight explicit short keys in the expanded directed system

The Lean theorem
`RectangularH3.SubmissionWave29.official_iff_expanded_residual29`
takes no arguments and proves a biconditional, not a complete H3
proof. Its left side is `H3Exact`. Its right side is the conjunction
of the two literal short-axis lists (3+5 entries), NarrowMinimal26,
NearMinimal26 and LongMinimal26. The last three branches all use
`DirectedGeneral28`, not just the earlier directed gate. No
unconditional proof of these outstanding branches is claimed.

Use Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
with `ShortSmallRoster29`, `DirectedResidual28` and their complete
dependencies on LEAN_PATH, including the earlier pencil packages.

    sha256sum -c SHA256SUMS
    lean -j1 -M4600 -DwarningAsError=true -o H3ExpandedResidual29.olean H3ExpandedResidual29.lean

The log records elaboration and the standard axiom set. The DIRECT
manifests identify this build; a fresh transitive kernel replay or
official submission is not claimed.
