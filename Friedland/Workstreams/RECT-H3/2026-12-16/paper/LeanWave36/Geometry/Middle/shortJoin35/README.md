# Exact 2+3 to 2+2 short-roster splice

RectangularH3.Middle35.Short.five_iff_four uses the newly checked
(12,89,95) grid to remove exactly that obligation. Its left side, Five,
uses the same concrete lists and universal quantifiers as ShortFive32
in Early32Roster (ShortTenTwelve27 unpacks two SeedList predicates).
Hence splice composes with small_refined_iff_five32, and splice_target
with official_short_plateau32. The cheap equivalence is checked here
without another combined import of the old large chart archives.
four_atoms states exactly the four remaining witnesses:
(10,133,136), (10,154,155), (12,120,124), (12,139,141).
Requires Zip12_89_95W29Grid. No proof of the four or larger branches
is asserted.

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Build the imported modules first and put their roots on LEAN_PATH.
DIRECT_SOURCE_SHA256 and DIRECT_OBJECT_SHA256 identify the local inputs.
Replay in this directory:

    sha256sum -c SHA256SUMS
    lean -M4600 -j1 -DwarningAsError=true --root=. -o Early35Short.olean Early35Short.lean

The log is a local Lean elaboration, kernel check and axiom audit.
It is not an independent recheck of the entire dependency graph, nor
an official submission or an unconditional proof of H3.
