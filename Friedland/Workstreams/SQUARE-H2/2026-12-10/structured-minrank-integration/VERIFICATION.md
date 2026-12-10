# Structured minrank integration: exact target and current verification

Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2; original statement blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc. Parent 66b970b9e4a5e235d769ded3c0084b2c84d0a7a9. This is the manual square H2 stream, not the rectangular branch.

New verified strict individual modules from run 48473372162 at b2ba622:
- Job 148902873994: GroupBasisSelection (3.1s), GroupNonbasisPivot (3.4s), final exists_selected/covers allowed axioms propext, Classical.choice, Quot.sound.
- Job 148902873663: OrderedBlockPivot (3.6s), RowSpanIncrement (3.9s), final recovers/deficient_relation allowed axioms. Later TripleGroupRelations failure means the entire job did not pass.
- GroupChartComposition failed at secondDen missing Fintype complement, producing downstream denominator mismatches. b5ee4bb26b10164771b81219530916608383212a fixes that declaration. TripleGroupRelations actual errors (dependent Fin bounds, coercions, sum bound, forall specialization and accidental substitution of the time label) repaired dc56e3a31fdc9937038c929809aed1d7b5cb1ebb. Initial structured rank errors (complement Fintype, incorrect invertibleOfIsUnitDet API, missing J arguments, repeated Nat.card rewrites, identity matrix type) repaired a17340dce106ccaadd07d3809e8f498aba3526ea. These repairs remain UNVERIFIED at this observation.

New actual proof-code candidates (all active root imports, none yet confirmed built):
1. NormalizedChartExclusion: normalize one genuine affine parameter to 1, use finite product of scalar radial relations, including equality at affine parameter budget; weighted scaling permits determinant-cleared matrices.
2. MarkedBlockCharts: exact sum of actual marked block ranks, affine row basis charts and parameter bound (2G-1)c.
3. MarkedSchurReconstruction: rank-size marked pivot leaves zero marked corner, only two extra rectangles of size c*u, adjugate numerator is det(A) times the actual original matrix and has weighted degree c+1 (including empty pivot).
4. StructuredChartScaling: scale actual basis/core entries and preserve dimensionless row/column coefficients.
5. StructuredMinrankCover: finite rank profiles and actual marked/residual selected pivots; recover original matrix up to nonzero scale, count all independent parameters, normalize and apply common scalar radial exclusion. Keep zero diagonal and G=1 => marked rank c=0.
6. StructuredClosedBudget: connect feasible natural subtractions to previously checked integer schur_closed_bound. Use H(k+2u)-ceil(3H^2/4).
7. PairStructuredMinrank: equal-slope fiber equivalence to original marked labels; pull the common polynomial back to the original radial tuples and combine with previously verified sparse first-rank-one gate. The conclusion is rank > H for every nonzero first direction under the literal structured and carrier bounds.

These are the complete source-level chain for the structured scalar/pair minrank gate, not a verified Lean theorem chain. No claim that the weaker exact local pair corank (common-factor exceptional stratum), the entire group detectors, actual global satellite geometric embeddings and common factor quotient construction, all even/odd anchors, or exact official H2 proof are complete. The latest existing finite count is 22/40 jet and 11/22 cross =33/62 checked; source count 62/62. No new finite tile success claimed this turn. H1 PR227367 open/unmerged, mergeable=false at latest read; this observation is not a diagnosis of the cause. No official branch mutation, no attempt to bypass the upstream checker.

Round 11 targets remaining actual failed modules and new structured/satellite modules. Successful GroupBasisSelection, GroupNonbasisPivot, OrderedBlockPivot, RowSpanIncrement, SharedChartExclusion removed as explicit top-level diagnostic repeats (they still build as dependencies). Full strict workflow, version pins, kernel/axiom requirements unchanged. Local Lean not available; all new modules must be checked by CI. No duplicate dense matrix data. 
