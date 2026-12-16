Kernel arithmetization of packed GF(5) right inverses for the anchored character theorem. Twelve-bit lanes; the proof bounds every individual product digit and checks a recovered quotient packed into the same lanes. A separate precheck verifies the masks. Each output row is indexed by its (j,k) pair because the first coordinate has weight i and a ≤ n. A checked left inverse to each candidate address table prevents collisions. The quinary syntax decodes to literal Nat constants and certifies no facts.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
