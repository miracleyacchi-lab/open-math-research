Genuine GridSpan for 12-62-65. Anchor.grid glues the independently verified GF(5) character witnesses after integer determinant lift to a common complex specialization, using the same literal anchors in every bucket. The matrix right inverses include all coordinates, not just complements of the fixed crosses. No assumption from external seed search appears in the statement.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
