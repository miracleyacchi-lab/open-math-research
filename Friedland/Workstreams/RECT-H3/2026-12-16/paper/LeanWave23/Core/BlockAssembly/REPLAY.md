# Symmetric literal block assembly (Wave 23)
Compile SymmetricBlockSlice.lean, then SymmetricBlocks.lean, with Lean
4.33.1 and the same Mathlib/Target/ProjectedTangent caches used by
the rectangular H3 project. Use -j1 -DwarningAsError=true.
The first module needs only the displayed Mathlib imports. The
second also needs the compiled ProjectedTangent (plus its imported
Target stack), and the first module. The output logs record each
proved theorem's allowed axioms. No fixed numerical LocalFull
hypothesis is discharged by this capsule.
