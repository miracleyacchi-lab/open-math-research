# Verification

Rank-target arithmetic independent BigInt replay passed 20496 cases. This does not check Lean or the geometric overmark witness. All new Lean source uncompiled; no local Lean/lake. Explicit normalized rank premise retained. Latest full workflow pending at inspection and intermediate pushes were auto-cancelled; no CI success asserted. Changed-blob and expected-head checks, not a local full guard. No official mutation.

Source readback repair: the polynomial matrix now uses the three literal arm entries directly, instead of instantiating the field-only tangent helper over the polynomial ring. Also use explicit projection reindexing and the exact multiplication identity for rank_target. No alteration to the rank premise or geometric claim. This revision remains uncompiled.
