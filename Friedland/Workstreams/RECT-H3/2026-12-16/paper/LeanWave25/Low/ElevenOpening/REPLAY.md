# The early eleventh-axis even gap-eight plateau

Lean proves the genuine integer-grid statement `QuotientBinary.seed_11_12_20 : GridSpan 11 12 20 65`. The 67 quotient rows use 1,340-bit coordinate blocks. Raw hexadecimal subproducts are not inputs to the theorem: both parts are recomputed by kernel reduction, then put together by the previously verified binary half-check. Old radial directions, word bounds and label transposes are checked separately. Canonical soundness links the packed arithmetic to the actual full tangent span.

`eleven_even_eight_initial` propagates the seed through every even width from 12 to 22. `eleven_even_eight_iff` reduces the entire even family to one actual remaining seed, (11,24,32;130). The list equivalence removes the first key, giving 56 from the local 57. This packet alone does not claim to close the remaining seed. Baseline 1227d0efd8a1a8ce87509def2cefa29814147747.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
