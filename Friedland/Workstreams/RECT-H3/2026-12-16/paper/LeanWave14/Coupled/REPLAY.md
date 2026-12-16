# Wave14: positive-excess matching reduction, checked scope

Lean 4.33.1; compilation flags `-M3072 -j1 -DwarningAsError=true`.
The adjacent .log with each module is the captured canonical axiom audit.
Build module files in the following order, with Wave13 and its previously
pinned dependency closure on LEAN_PATH:

1. MatchingWeightedLift (imports Wave13 MatchingEZeroGlue)
2. MatchingPrimalLimit
3. MatchingOffWitness (imports Wave13 root MatchingJointDonor)
4. MatchingOffChart
5. MatchingPrimalCharts
6. MatchingPrimalAssembly
7. MatchingOutsideWitness (imports Wave12 MatchingSliceMatrix)
8. MatchingTiltedCoordinates
9. MatchingPositiveBudget (imports PlateauEndpoint)
10. MatchingPositiveGate (also imports Wave13 MatchingZeroExcess)

The top theorem `grid_of_positive_donor_budget` gives the actual bounded
integer-grid witness for the given grid rank r if the one-receiver
`primalMatrix` rank test has a raw-factor witness for each receiver.
This obligation is local and explicit; unmatched donor tests, simultaneously
imposing all raw-factor conditions, exact common point motions, genuine
tangent-row membership, two nonzero specializations, axis permutation and
the bounded-grid bridge are checked. The companion `count_outside` is
unconditional in the stated positive-excess budget region. The projected
outside ranks and the tilted private-plane/radial characterization are
checked separate building blocks.

The remaining proof is the connection of those coordinate building blocks,
including the basis-open intersection in fixed middle planes, to the full
single-receiver `primalMatrix` specialization. PRIMAL_LOCAL.md records the
paper construction, not a Lean proof. No unconditional positive-excess H3
parameter range is claimed closed by this packet.
