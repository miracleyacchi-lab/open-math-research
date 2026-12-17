# Replay

Use Lean 4.33.1 and pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `sha256sum -c SHA256SUMS` here. Compile each module with
`lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean`,
then run `leanchecker -v MODULE` with the same project and Mathlib paths.
Use the 4,450,000 KiB memory guard and serialize large checks.

- Divisible: first ThirdDivisibleRank104, then ThirdDivisibleGrid104
  over the original Wave103 Recovery closure and verified Wave102
  cyclic plan. ThirdSmallExactGates104 only needs ThirdFourExactTrigger102.
- Pointwise: the exact 10 new source paths and order are given by
  Pointwise/PROVENANCE.json and ORDER, relative to the parent pinned tree
  and the Wave103 geometry closure. Build the Wave102Addendum checker
  and soundness and the Wave103 numerical adapters, then SignedDemand103
  and Grid103. Use old checked chunks 000–009,249 and new 010–017;
  build the matching aggregate modules. audit-increment104.py is an
  external data audit, not a replacement for the Lean proofs.
- Low axes: use the same pinned Split26 dependencies and portable
  patches as Wave103/Portable. Verify each route-file module before its
  terminal. The search and generator are not trusted by the kernel.
- Canonical: restore SliceOpen, then SliceLift, then ThirdCanonicalIndependent104,
  all using the original theorem's GridSpan type.

For the entire a=8 branch, build the two initial-band modules,
EightMiddleGapThreeRoutes104, EightMiddleGapThree104, and
EightAllGapThree104 over the Wave103 unified geometric theorem.

The coupled canonical-slice path builds MatchingSliceLocal104,
MatchingSliceGeometry104, then ThirdCanonicalMatching104. It uses
genuine crossed donor rows imported from the pinned Wave103 geometry.

For the exact dispatch use Route/PROVENANCE.json and NEW to restore
the pinned analytic branch on top of Wave103. Recheck EarlyThirdAnalyticGrid100
and ThirdGapGridOfRemaining104 on the same path. The remaining small,
canonical and finite premises in the dispatcher are explicit.
