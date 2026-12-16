# Directed selector and critical-plateau reduction with exact short lists

RectangularH3.SubmissionWave32.official_short_directed32 joins the
directed gate with the two a=10 and three a=12 short roster entries.
official_short_plateau32 additionally projects any later selector hit
of the same rank. Each is a closed equivalence, not a proof of its
right side. There are still three unrestricted residual predicates
(narrow, near and long) besides the five short entries. Each short
entry is (b,c-b).

Requires plateauGate32, ShortSmallRoster28, ShortA10Drop92W29 and
ShortA12Drop69W29. The memory-heavy early atlas is intentionally not
imported. The separate official_short_extra32 takes a further
pointwise grid lemma for use with the independently verified
wing_gate_grid31 or another gate. No combined heavy terminal or full
graph replay is claimed.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early32Roster.olean Early32Roster.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
