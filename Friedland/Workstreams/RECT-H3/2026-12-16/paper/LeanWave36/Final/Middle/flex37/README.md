# A flexible outside-budget construction using a list of marked strips

Middle37.Flex.Valid.build realizes a single arbitrary positive-width
strip, with its actual integer owner count and matrix fee, using the
pure transverse arm lemma in either orientation or its excess form.
A list can mix arbitrary widths, owner counts and multiplicities
independently. No exact inside-cell volume, common residue class or
common deficiency quotient is required. Frame.finish pays the full
outside height once and extends the tail to b; Allowed.fits performs
this construction after checking precisely the listed inequalities.
This is a sufficient criterion, not a proof that every dimension
has a passing list. Imports Early37RibbonCell.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early37Flex.olean Early37Flex.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
