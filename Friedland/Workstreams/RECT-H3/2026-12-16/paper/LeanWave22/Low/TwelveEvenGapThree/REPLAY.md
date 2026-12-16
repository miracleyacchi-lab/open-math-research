# 12 rows and even width, third short gap: exact plateau routing

The generic endpoint criterion and prior matching and pencil constructions prove the unconditional windows b=14–16 and b=40–60 (even widths only) at c=b+3. A closed-interval proof does not need earlier unresolved seeds.

The whole class is exactly equivalent to six individual grid seeds, at b=12,18,22,28,62,130 and at their respective expected ranks 59,93,116,151,353,760. Each is needed only on its own plateau; the last has an unbounded stable lift. This packet proves no one of those six literals. It reduces the entire infinite parity/gap class without a dimension sweep or a numerical rank assumption.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
