# Bridge for the thin 10×29×35 arithmetic certificate

The heavy proof does not duplicate the 6.8 MB witness data. Its Q10_29_35, Q10_29_35_red and transpose names are definitional aliases to the checked Thin19 data. The accepted thin old/radial and packed-width checks are assembled symbolically; the transposes are checked directly. SeedThin10_29_35Link connects the thin row and product statements to the original proof predicates by definitional equalities. This packet certifies the input and bridge, not the separate terminal GridSpan module.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
