# RECT-H3: genuine kernel arcs and exact support rank accounting

Local Lean 4.33.1 compilation and compiler axiom audit; pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, one guarded compiler process at a time (-M3350 -j1 -DwarningAsError=true). Build against the previous verified branch. Build the jet, pivot arc, and full arc modules in order; separately build the range projection and constant-rank Schur modules. PaperSchurOnArc83 combines them and PaperInitialKernelSection83 follows it. The Hall proof uses the same pinned Hall overlay as Wave81 plus the previously verified EarlyHallCycle52.

- `PaperJetMatrix83`: Evaluate and differentiate polynomial matrix products at the initial parameter.
- `PaperPivotArc83`: Construct actual polynomial pivot-kernel sections with prescribed value and linearized velocity. Only the fixed initial determinant is inverted.
- `PaperFullKernelArc83`: The cleared Schur identity ensures the pivot-kernel arc satisfies every remaining row.
- `PaperRangeProjection83`: A finite rank bound plus top surjectivity excludes hidden bottom vectors.
- `PaperSchurConstantRank83`: The rank bound and an invertible coordinate pivot imply the denominator-cleared Schur identity in the original physical rows.
- `PaperSchurOnArc83`: A rank bound on the pivot open of an actual polynomial arc establishes the cleared Schur identity over the entire polynomial ring. Every compatible first jet is realized in all equations.
- `PaperInitialKernelSection83`: An initial kernel value alone extends to a polynomial section; differentiating gives the lift equation without assuming a velocity exists.
- `PaperSupportEval83`: Evaluation on spanning labelled support vectors is injective on the space of support differentials.
- `PaperFixedSupport83`: Exact equivalence of the invisible labelwise transitions with the product of the intersections of the fixed label spaces and the support.
- `PaperGaleCoefficient83`: Changing only the coefficient matrix gives any supported right-hand side when the actual labelled support rows span.
- `PaperGaleLiftRank83`: Exact rank of the projected lift map, conditional on all supported right-hand sides lying in the genuine Gale range.
- `PaperExactGaleRank83`: Insert the actual uniform intersection dimensions to obtain the exact supported-projection rank identity rank + cp = nullity + Rw.
- `CenteredBlockSupport83`: An actual projected full-kernel row vanishes off a designated receiver block when the stated velocity differences vanish there.
- `OuterNearReceiverPivots57`: Two owner and quotient pivots in the same normalized special matrix give a nonzero original minor for one nonzero parameter.
- `EarlyPairDegree59`: General finite exclusion-set Hall rule for adjacent pairs.
- `EarlyPairPaper59`: Apply the split Hall proof to the paper’s actual cyclic consecutive-owner pair and produce distinct valid common receivers.
- `WideOldColumns83`: The literal old columns in the two arms together with a single replacement bridge satisfy the old span bound.

These are steps toward, not a proof of, the official rectangular H3 theorem. The matrix arc statements quantify over genuinely fixed rows and do not assume membership merely to first order. For SMALL_SEAM, the actual fixed-mark Gale matrix still has to be cast into this constant-rank chart, with its support-motion image linked to the Jacobian criterion from Wave82 and to the moving incidence count. The rank theorem still explicitly requires supported ranges. No official checker or all-region completion is claimed.
