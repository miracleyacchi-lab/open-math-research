# Literal (7,39,40) and its exact short-axis consequence

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The dependency closure is the archived Wave23 SymmetricBlocks/ProjectedTangent bridge, Packed3BigCore and KernelBool and the prior G59 short-width routes.

1. Verify the NumPy-generated Seven39OrbitNum.lean is equal to the supplied literal (Python generation is not proof evidence). Compile it separately at 1150 MiB with Packed3BigCore and KernelBool on LEAN_PATH.
2. Compile Seven39OrbitLocal.lean (Vandermonde and block scaling).
3. Compile Seven39Orbit.lean, with SymmetricBlocks available, under warning-as-error. The exact theorem is GridSpan 7 39 40 130; no donor/owner prefixes are needed.
4. Compile ShortSevenOddBand.lean for all odd b≥7 at c=b+1 and the exact single-seed equivalence for all short first axes ≤7. If present, the later Bands module fills that seed.
5. H3ShortSeven24.lean removes ShortSeed39 from the exact official reduction; the equivalence itself is not the full H3 proof.

Normal compiler and axiom receipts accompany the sources; independently replayed modules are enumerated separately.
