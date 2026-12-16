# Sliced matching case 3: zero-excess branch

Core check order (Lean 4.33.1, `-M3072 -j1 -DwarningAsError=true`):
`MatchingCyclic`, `MatchingReceiverExterior`, `MatchingExteriorGlue`,
`MatchingCoupledRows`, `MatchingMultiLayout`, `MatchingDonorLift`,
`MatchingEZeroGlue`, `MatchingZeroBudget`; the top wrappers
`MatchingZeroExcess` and `MatchingZeroExcessFamily` additionally import
the Wave13 root donor chart and arithmetic packet.  The known
Wave12 common perturbation and grid modules are reused.

1. `exterior_chart` specializes the raw pair variables to coordinate axes
   and pays for all outside directions with distinct ordinary labels.
2. `multiBlock` and `multiDonorBlock` realize the same neighborhood
   graph in opposite directions; all owner and donor labels are actual.
3. The owner's common motion is its label scalar times the sum of
   neighboring receiver axes.  `multi_cross` is a literal difference
   of tangent columns at nonzero perturbation; the scalar denominator
   is nonzero for distinct label indices. Radial columns and
   receiver-private columns are already ordinary/owner tangent arms.
4. `grid_of_zero_excess_charts` combines all polynomial rank tests into
   one common specialization, not separate witnesses per receiver or
   donor. Its conditional inputs are precisely the donor/exterior matrix
   chart witnesses, and output is the actual bounded integer grid.
5. `exact_budget_exterior` converts the original zero-excess budget
   to the needed chart count.

Separate checked structural lemmas useful for the positive-excess
case: `MatchingSelectedCoordinates`, `MatchingBlockEvaluation`,
`MatchingIsolation`, `MatchingQuotient`, `MatchingTwoReceivers`,
`MatchingCaseThreeBudget`.  These do not assert that positive-excess
joint chart witnesses exist or that general H3 is checked.
