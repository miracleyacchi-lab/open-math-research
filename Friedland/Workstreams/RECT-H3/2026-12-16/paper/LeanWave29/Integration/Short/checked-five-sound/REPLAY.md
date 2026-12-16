Decode every finite product identity from the GF(5) kernel arithmetization into a literal matrix right inverse on a weight bucket, with the same prescribed coordinate anchors for each bucket. Valid for a ≤ n, s+f ≤ 12, nonzero dimensions and character order. The separate Anchor.grid theorem handles simultaneous complex lift and the genuine integer grid for all weights.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
