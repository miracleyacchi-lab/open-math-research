Per-character packed GF(2) block arithmetic for 12-23-25. Each file checks its own concrete right inverse directly against the mixed-radix tangent bucket, using XOR to prove all output coordinates at once. Distinct prototype specializations across buckets are allowed. This packet alone is arithmetic; OrbitBinary28 and OrbitBucketGrid28 provide the geometric and common-open descent.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
