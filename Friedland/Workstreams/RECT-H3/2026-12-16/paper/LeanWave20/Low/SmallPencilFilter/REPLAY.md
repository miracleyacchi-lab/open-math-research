# Filtering the short finite seed lists

This packet uses the Wave 20 rectangular pencil gate and Wave20Small. Their source checksums are in INPUTS.sha256. The SHA256 of SHA256SUMS for the seven-file Wide packet is 20de9cf437ad447522947785a5e568f3f1b6d869477f15ef3e924304f39a4e87. Run with Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474; put built dependencies on LEAN_PATH.

    sha256sum -c SHA256SUMS
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -j1 -M4100 -DwarningAsError=true --root=. -o PencilWideSmall.olean PencilWideSmall.lean
    leanchecker -v PencilWideSmall

The exact equivalence seed_iff removes every list member satisfying Certified using certified_grid from the checked rectangular packet. This is the proof of the geometric step, not a reflection-based estimate of the rank. The small_iff equivalence applies that step to the nine-, ten-, and twelve-row lists. The eleven-row list is unchanged. The kernel evaluates only the compact list cardinalities in seed_counts: 10, 34, 58 and 70, respectively. This removes 20 of the 192 listed seed obligations from the four prior lists. The separate seven/eight-row obligations are unchanged, and the remaining lists are not claimed to be solved.
