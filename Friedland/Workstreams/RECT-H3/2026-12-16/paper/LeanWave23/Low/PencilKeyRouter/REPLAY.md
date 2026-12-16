# Reusable short parity/gap router from a genuine key and pencils

`pencil_or_seed_band` composes the proved first-tick width reduction with a genuine grid witness at one initial width and the verified simultaneous pencil gate at every other relevant first width. The checked hypotheses explicitly name the prior route, the key predicate, the shared gap, and the width parity. The result is the literal expected-rank grid witness for every eligible width. `TenRoster23` isolates the previous source-filter expression so later exact list reductions need not import unrelated numerical witnesses merely to refer to the list.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
