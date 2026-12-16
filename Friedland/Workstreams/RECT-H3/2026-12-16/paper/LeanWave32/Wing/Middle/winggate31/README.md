# Early wing, endpoint witnesses and official residual integration

RectangularH3.Middle29.Early.grid_except31 removes two a=13 keys from
the 59-key early registry by genuine orbit certificates. It proves
GridSpan in the early wing 13 ≤ a ≤ 24, a ≤ b ≤ 64, b < c ≤ L+4,
Strict a b c, unless (a,b,c) is in the 57-key list pending31. This is
11,239 of 11,296 early formats at this gate. The list is not claimed
minimal under other gates. thirteen_iff_deficit leaves only DeficitEnds
for a=13 and 13 ≤ b ≤ 64. official_iff_57 retains the 57 witnesses,
the whole wing's DeficitEnds, and every strict format outside the wing.

RectangularH3.SubmissionWave26.wing_gate_grid31 supplies an unconditional
pointwise grid theorem for the disjunction in WingGate31. In addition
to the early cases above this includes the proved three interior fields,
deficit ≤ L+2 and the simple/certified rank-plateau tops. with_wing31
allows combination with an independently proved selector G and retains
the arbitrary small residual S. Neither S nor the other terminal
obligations are silently accepted. Dependencies include earlyOfficial,
axis13done, Wave27OptimalClosure and their imported proof packages.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early31Wing.olean Early31Wing.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
