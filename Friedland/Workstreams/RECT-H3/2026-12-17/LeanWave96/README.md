# Rectangular H3 Lean Wave 96: third-gap physical allocation

[Prior seven-bundle early plan](../LeanWave94/EARLY_SCOPE.md). The intended single bundle is item 3, physical allocations under the routing and slot margin hypotheses of [THIRD_GAP §2](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/balanced-hessian-and-third-gap/THIRD_GAP.md#2-one-transport-lemma-at-all-positive-classes).

Exit requirements: actual one-to-one original-label allocation; consecutive paid and residual packets on the same route; coherent multi-class allocation enforcing original sender classes and physical legal edges; actual modulo receiver slots without collisions inside a packet; weighted capacity and derivative-ticket demand on the same receiver labels. No claim about realizing those tickets as derivative rows of one genuine full-rank tangent data set. Balanced-word/rounding estimates and finite certificates also belong to separate bundles.

Checks: guarded Lean 4.33.1, one job, 3350 MiB Lean cap, warnings as errors with the named theorem's axioms printed. Any separately recorded leanchecker replay trusts imported declarations. This is not official checker acceptance.

The exit theorem is third_gap_numeric_frame96 in EarlyThirdGapFrame96. It constructs each plan from (1), including actual consecutive target interval coverage, then uses the same class-specific routing and position index for (2). It preserves the original full-cycle successor, not a successor within the class. For submargins, apply the roster at the used margins and include its labels into the full donor ranges through the provided margin inequalities. The theorem verifies the combinatorial requirement only.


Closed exactly 1 prior bundle: early item 3, the physical allocation at the paper margin hypotheses. Early now 6 remaining bundles; combined estimate 76, with shared work counted in more than one field. 

Guarded Lean compiler PASS (18): `EarlySpecifiedPrefixJoin96`, `EarlyFullConsecutivePackets96`, `EarlyPaidTargetReorder96`, `EarlyPaidPhysicalModulo96`, `EarlyClassRoster96`, `EarlyPhysicalMulticlass96`, `EarlyResidualPhysicalModulo96`, `EarlyResidualPhysicalCover96`, `EarlyWeightedSlots96`, `EarlyWeightedFrame96`, `EarlyGlobalWeightedSlots96`, `EarlyThirdGapFrame96`, `EarlyFullBoundaryPackets96`, `EarlyFullPrefixPackets96`, `EarlyPhysicalPacketPlanCore96`, `EarlyHallPacketPlan96`, `EarlyPacketCyclicSlots96`, `EarlyPhysicalPacketPlan96`.
