# CORE_FANS: first literal diagonal check and reduced matrix

Scope: item 4 only. Together with the previously verified distinct-block pair `SmallWideCoreCrossOrdered150`, the pinned CORE_FANS list now has two independently checked concrete rank witnesses out of 76. The diagonal uses the same physical list in both roles, includes first-factor equations, and proves ordered cotangent vanishing through an 18-pivot submatrix of the literal 75 rows. No independence of two copies is assumed for the diagonal.

The separate `ordered_zero_of_reduced_matrix151` proves that a surjection onto the unselected-row kernel and an injective composed coefficient matrix suffice for true ordered cotangent vanishing. It permits the smaller archived kernel-basis column count for later certificates.

## Dependencies and replay
- Parent `29f7bf0be7414103798a2bcd6e3772ed7616e146`, `PaperProofFromH3-Row4PlainAndShared/Core/SmallWideCoreOrderedMatrix151.lean`.
- `PaperProofFromH3-Row4ActualRanks/Core/SmallWideCoreCrossData150.lean` and `SmallWideCoreCrossOrdered150.lean` in the sibling directory.
- Rebuild in the order DiagonalData, then Diagonal and ReducedMatrix, with the pinned Lean and Mathlib, `lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean`, and `leanchecker -v MODULE`. Adjacent receipts record successful strict and independent replay.

Standalone witness checks and the reduced-matrix lemma do not establish the global quotient-to-Grassmann normalization, common record dominance or `GridSpan`; item 4 remains open. Item 13 is untouched.
