# Augmented tangent split: shared parameters and actual base matrix

`SplitRaw26` defines the parameter, column and row types and the actual matrix of full tangent owners plus A/B/C-only labels. `SplitSparse26) gives the two injective child parameter maps and masks out only the unused third-axis coordinates. The `SplitCore26.generic` theorem turns a realized child's full rank into a principal open on any common parameter space containing its coordinates. `SplitShare26.realize_children` obtains both full-rank children at once, by multiplying nonzero minor polynomials on the same complex affine parameter space. It does not assume that the two configurations are independent. `SplitLeaf26.small_realized` verifies the actual unique nontrivial (2,2,3;0;3,3,0) leaf, an integer right inverse of its literal projected tangent matrix, and casts the right-inverse identity to the complex field. This checker does not derive full rank from arithmetic counts.

This packet supplies AOP foundation and one nontrivial leaf. It does not by itself assert a parent matrix gluing theorem or any final GridSpan. Join the supported-block, split, relabeling and official-target bridge from the cyclic companion packet. The 408-node checked derivation is an input dependency from Wave25.

The lean files under Mathlib in INPUT_SHA256 are relative to the pinned Mathlib checkout with ordinary dotted module paths. Early modules were checked at 1850M memory; the two generic-openness modules used the shared guarded 3500M lease.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Input source hashes are in INPUT_SHA256 (flatten paths when comparing). Verify with compiled earlier dependencies and the current folder on LEAN_PATH, reading ORDER one module at a time:

    while read -r m; do lake env lean -M3650 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1; done < ORDER

SHA256SUMS binds sources, logs, and dependency input metadata. Empty logs mean successful silent modules. This records local Lean compilation/kernel checking; no official checker acceptance or unconditional global H3 is asserted.
