# Carry-free transpose and two-slot lookup
For a fixed row and output e, pack the full inverse with the prototype t
at position r*e+t, r=s+f. Multiply by the coefficient vector in reverse
base-4096 order and take digit r*e+(r-1). The selected digit is the
ordinary dot product. The proof bounds *all* lanes, not just selected
ones: at most 112r per arm (each factor ≤4, inverse digit ≤7), hence
336r≤4032. This handles convolution spill across neighboring output
blocks. The center mask and modular quotient are proved by elementary
Nat digit identities. No inverse entry, Euler condition, or rank is trusted.

A second improvement scans only indices (i,k). The supplied inverse list
has two slots for each B weight. The covered predicate explicitly proves
every second coordinate j occurs in one of these two slots. At a true
bucket row, the weight h-i-C[k] equals B[j], so the corresponding slot
must have been visited. Sentinel slots never replace true rows. Bounds
for other proposed slots are not needed to establish this implication.
The arithmetic modules do not by themselves assert a GridSpan.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
