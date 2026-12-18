# Rectangular H3 item 4: ordinary paired format

The complete ordinary paired format `(16,71,131;689)` is now proved by `ordinary_format_grid_expected`. All 16 certificates use one shared family of raw middle and third variables and are joined before passing to the bounded integer grid.

The prior checked paired format is `(15,66,118;593)`. This is a continuation
of the [fixed predecessor](../PaperProofFromH3-Row4BatchReceivers/README.md),
`632ed05ab07b70d15f5a98613fa30c328120bf0e`. Unchanged earlier verified modules are reused at that commit, not copied
here. Proof is newly strict Lean + independent kernel-checked; Draft is not a
verified dependency. Replay records stages, run times, and peak RSS. See LEDGER.md
for the exact distinction between proved and open items.

Use the predecessor's pinned toolchain and transitive build path. Load modules in
Lean import order. For newly checked modules, replay with `lean -j1 -M3350
-DwarningAsError=true -o MODULE.olean MODULE.lean`, then `leanchecker -v MODULE`.
Use one heavy process at a time. The predecessor's runtime configuration was not
changed. Use `sha256sum -c SHA256SUMS` to check this delta packet.

[Follow-up: generic catalog proof and exact pilot scope](../PaperProofFromH3-Row4CatalogLean/README.md).
