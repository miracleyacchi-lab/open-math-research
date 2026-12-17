# BOUNDARY 3D own-column geometry and common-rank interface

Frozen input: BOUNDARY, commit `406860f29b06ae98dba887dbedf753496ea0803d`, Git blob `379b01c58c29d886425afcba508535a2fc5aaf98`, SHA256 `86bf034b062559c109500c89c2fd5324a7dd1e7c2c94aab2a3cd4c9c7b430086`; 3D block and concluding common evaluation. Continues the verified Rado/common marked model at `/tmp/h3-odd139-rado` (manifest `c017a592ed934d387ce80113a3d1cd0f15482be405c28b7d49926b9566d23cd2`).

- `Boundary3DQuotient141`: `ownBothQuotientEquiv` is an actual linear equivalence between the annihilators inside both own arms and linear forms on the two line-quotient axes. It uses `liftQ₂` and independently verifies both surjectivity and injectivity. Its dimension is `(dim A−1)(dim B−1)`. Every remaining scalar test commutes with pullback.
- `BoundaryRankOnePairs141`: explicit distinct standard coordinate product tests give a surjective scalar evaluation for any admissible number of labels. All assignments of scalar outputs are lifted symbolically. Rank-nullity gives the exact residual dimension.
- `Boundary3DRank141`: transfers coordinate pair witnesses to any chart; even when both own marks are fixed, test vectors are lifted through the actual line quotients. Specializes to original BOUNDARY parameters and gives local W=3u+2−eps and Hᵢ=u−eps with eps=0 or 1. These are per-block witnesses, not claims of an already common configuration.
- `Boundary3DColumns141`: all literal owner and exterior tangent equations exactly match W/Hᵢ, with the remaining exterior arm acting by its actual single shared linear combination of columns. The extra third arm is the single common pair added in every column, not separately chosen column tests.

Optional modules included only if their guarded strict and independent replay checks pass:

- `BoundaryCommonRank141`: mixed-size polynomial matrix ranks admit a shared marks vector using finitely many rank certificates and a nonzero polynomial product. An existing open condition in the same variables is preserved. Applications must still construct their actual polynomial matrices and prove each separate witness.
- `BoundaryUnquotientedRanks141`: final common symmetry and coverage can be tested on unquotiented augmented sums with the actual 3D image. Full total rank and symmetric sum-ranks in that same configuration imply the previous common-quotient Rado endpoint.

Not finished: generic simultaneous witnesses for the full 3D block's coupled exterior tests, especially its correlated 3D triple/rank evaluations and connection to common first/third marks, then full odd-diagonal GridSpan. No accepted final H3 or submission check is asserted. Strict Lean 4.33.1 and independent replay are guarded and recorded in `*.stats`; Mathlib fixed to `0df444a360eaa60ab8c11dca51a86af692955474`. Only entries in `SHA256SUMS` are claimed checked.
