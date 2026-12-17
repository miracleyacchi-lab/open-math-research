# RECT-H3: moving incidence charts and physical column selection

Local Lean 4.33.1 compilation and compiler axiom audit; pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, one guarded compiler process at a time (-M3350 -j1 -DwarningAsError=true). Build against the previous verified branch. Compile PaperLocalizedPivot81 before PaperPivotIncidence81 and PaperCommonDenom81; PaperSelectPivot81 before PaperCellPivots81; PaperPivotIncidence81 and PaperCommonDenom81 before PaperJointCellChart81. The other imports are named at the head of each file.

- `PaperNestedGraphCoeff81`: Compose the two nested graph coordinate matrices to get the actual polynomial coefficients of linear cell tests; specialization commutes with this composition.
- `PaperLocalizedPivot81`: Over the chart ring localized at the chosen determinant, coordinates defined by the adjugate specialize to the actual kernel coordinates.
- `PaperPivotIncidence81`: Every solution of the incidence on a chosen nonzero pivot open occurs in the specialized chart. Parameter counts below the output count yield a nonzero polynomial relation.
- `PaperSelectPivot81`: Every surjective finite test matrix has an invertible square minor made from its actual columns.
- `PaperCellPivots81`: Independent dual tests at every actual cell admit pivot minors for one ambient value basis.
- `PaperCommonDenom81`: Use a shared denominator product for all cell quotients without adding parameter coordinates.
- `PaperJointCellChart81`: Joint chart covers every cell solution under its actual pivot and one common denominator. If the parameter deficit is strict, the full joined array satisfies a single nonzero polynomial.
- `PaperFiniteIncidence81`: All finitely many thin strata lie in the zero set of one nonzero polynomial given by their product.
- `CenteredFullProjection81`: Project a genuine full-donor charge into the shared receiver quotient with the contribution of each actual point made explicit.
- `PaperOwnerPoly81`: Each chosen owner coordinate specialization yields a nonzero minor as a polynomial in the actual label coordinates.
- `WideBridgeSupport81`: The normalized left and right bridge columns use only their own prior anchors and supplemental variables, not the fresh radial labels.
- `EarlySkeletonHall57`: A finite Hall criterion from individual row degrees and column miss counts yields an actual edge-respecting allocation.

These are steps toward, not a proof of, the official rectangular H3 theorem. In SIX the actual joined flag and cell parameter count and its comparison with support movement still need to be established. In the transport portions the numerical rank and capacity of the actual configuration still need to be proved where they are hypotheses. No independent whole-project replay or official checker pass is claimed.
