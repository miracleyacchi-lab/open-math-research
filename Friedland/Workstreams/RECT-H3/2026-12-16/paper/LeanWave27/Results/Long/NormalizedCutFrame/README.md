# Rank-preserving coordinates for arbitrary cuts (Wave 27)

Paper: MIXED_GROWTH §2 (8) and FORTYEIGHT §3, within integrated proof 406860f29b06ae98dba887dbedf753496ea0803d. Prior Lean builds: FortyEightProducts, FortyEightPlaneChart and CutProducts26 and their dependencies through b620ca32733ff9acba491b58f05e70c311a63c97.

1. CutFrame27 normalizes every cut of an independent parent list f in the given ambient vector space. The chart comes from the preimage of the cut under the one injective linear combination map. Its pivot is the identity, and the columns really span the cut after mapping back to the same ambient space. This includes zero-dimensional cuts.
2. FunctionProduct27 proves that using any spanning list for each cut gives exactly the original productSpace of functions of a single common variable, not a direct tensor product in separate variables. The polynomial-to-function linear map is injective over infinite fields.

The normalized chart does not itself assert that the parent basis coefficients avoid outside marks. See the further owner descent for that distinct question. These are unconditional component theorems, not an unconditional H3 proof or a submission.

Build in ORDER with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, this directory and prerequisites on LEAN_PATH. Verify 'sha256sum -c SHA256SUMS'. Then use 'lean -M3350 -j1 -DwarningAsError=true --root=. -o MODULE.olean MODULE.lean'. Logs include standard-axiom audits. BINARY_SHA256 records the local build, not a portable output requirement. No external checker pass claimed.
