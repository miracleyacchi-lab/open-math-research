# Four further actual a11 short grid witnesses

The proof fills four further genuine tangent-grid keys through the checked generic AOP route semantics: (11,106,107;562), (11,147,152;798), (11,192,195;1040), (11,215,216;1161). All proof nodes use the same four small leaf patterns and no new numeric determinants. The `eleven_checkedC` theorem provides the exact four-key witness class with only the standard axioms. Separate roster terminal may verify independently; this packet alone names the four actual witnesses.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
