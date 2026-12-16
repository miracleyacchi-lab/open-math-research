Pointwise coverage except two triples, plus a two-way short-axis reduction for 10 ≤ a ≤ 12, a ≤ b < c ≤ a+b-2.
This family is equivalent to the conjunction of the two literal grid
obligations (12,120,124;703) and (12,139,141;811). The implication
back to the family uses actual full-width coverage for 10 and 11 and
the verified roster reduction at axis 12. It does not discharge those
last two obligations, does not use any bound on b, and does not cover c>L.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
