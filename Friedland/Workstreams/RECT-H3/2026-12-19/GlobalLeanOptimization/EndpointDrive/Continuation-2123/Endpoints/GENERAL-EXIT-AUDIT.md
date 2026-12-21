# Exact general-exit audit against P21
P21 is `scopeAfterA17Next52018`; its accepted Root is
`RectangularH3.Backwards107.official_after_a17_next5_2018 : H3Exact ↔ Ends scopeAfterA17Next52018`.
Use the exact pinned objects, not an independently accepted older official root.

## General witnesses already consumed (no additional cut)
- `RectangularH3.EarlyTransport46.third_gap_analytic_pure_grid100
  (ha : 25 ≤ a) (hb : 6*a ≤ b) (hb' : 696 ≤ b)
  (hne : expected a b (a+b+1) ≠ (a*(2*b+3)) ⌈/⌉ 4) :
    GridSpan a b (a+b+1) (expected a b (a+b+1))`.
  The exact predicate including `c=a+b+1` is `thirdWideNonFourHitNext`, consumed by `OfficialAfterThirdWideNonFour` in the current ancestry. No application to `b<696` or equalities.
- `allPencilSpareHit_valid_0243 : Valid allPencilSpareHit0243`, for
  `ShortPencil.Wide.Certified a b c ∨ Spare.Slice a b c (expected a b c) ∨ Spare.Slice b a c (expected a b c)`.
  Both orientations were already consumed by `OfficialAfterAllPencilSpare0243`.
  `all_boundary_matching_valid_0702 : Valid allBoundaryMatchingHit0702`
  (`Boundary.Matching.Covers`) is already consumed too.
- The checked `paired_four_new_widths` of
  `h3-centered-width-recovery/paired-four-cover-K/CenteredFourNewPairedWidths.lean`
  supplies `GridSpan a b c (expected a b c)` on
  `((a=41 ∧ (b=43∨b=58∨b=77)) ∨ (a=42 ∧ b=55)) ∧ pairedShape a b c = true`.
  Inspection of each strict/kernel archive leaf confirms only c=138,166,199,161 respectively;
  exactly these are already among `centeredSevenPairedHit0115`, not additional whole-width coverage.
- `RectangularH3.Backwards107.valid_higher_static_budget_2018 : Valid higherStaticBudgetHit2018`
  and `valid_case3a_high_split_minimum_0925 : Valid sharedSpineCase3aHighHit0848`
  are preserved already. No appeal to broad informal higher branches broadens their predicates.

## Reusable but not new accepted exclusions
- `RectangularH3.Gale.grid_of_gale1920 {a b c r h : ℕ} (hdim : h+c=r)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (Γ₀ : Matrix (Fin h) (Fin r) ℂ) (h₀ : GaleDirect id Γ₀ x y) :
    GridSpan a b c r` is accepted. Need the same-label, same-x/y actual `GaleDirect`; arithmetic/rank in an unrelated quotient does not suffice.
- `RectangularH3.Centered.FloorRoster.paired_26_width103_shape
    (c : ℕ) (h : ResidueGridAudit.pairedShape 26 103 c = true) :
    GridSpan 26 103 c (expected 26 103 c)` has an old historical execution observation
  in `h3-recovery-publish/CENTERED/AGGREGATE-VERIFICATION.txt` but no reconstructed direct .olean/log closure there.
  Before any cut, recover and pin exact artifacts, and check actual Strict+Scope+Cap intersection, not the 38 shape points as 38 current unresolved endpoints.
- `afterHit` retains the original `Cap full`. A live endpoint cannot have
  a larger strict c on the same expected-rank plateau under the same widths;
  cutting an intermediate c does not make the fixed first cap disappear.
  `CoordinateCutRange1624` implements the corresponding endpoint restriction
  for BAND/D8, already audited. Rank-preserving projection is sound but not a
  new blanket equal-rank exclusion on P21.

## UniformGlobal long divisibility is subsumed by the accepted Spare cut
Original source `/tmp/width103-recovered/deps/UniformGlobal.lean` (research source
recovered earlier), exact target
`RectangularH3.Packet.Multi.long_of_either_divides (h : Strict a b c)
    (hl : L a b ≤ c) (hD : a ∣ expected a b c ∨ b ∣ expected a b c) :
    GridSpan a b c (expected a b c)`.
It is unnecessary to reconstruct this module for the current root.

Indeed put `r = expected a b c` and `D = a+b+c−2`. By the definition of
`expected` and positive D, `a*b*c ≤ r*D`. In the first divisibility case
write `r=a*m`. Since `a>0`, cancel a to obtain `b*c ≤ m*D`. But
`D = a + L b c` on Strict and `r/a=m`. Thus this is precisely
`Packet.Multi.Spare.Slice a b c r` from `MidSpareCritical`, i.e.
`b*c ≤ r+(r/a)*L b c`. The case `b∣r` instead gives
`Packet.Multi.Spare.Slice b a c r`, by the same argument cancelling b.
Both cases are explicit disjuncts of `allPencilSpareHit0243`, already
excluded on P21 and its successors; the redundancy even holds without
`L a b ≤ c`. Consequently the proposed divisible candidates (26,103,192)
and (26,103,236) are not new official live endpoints. This is the exact
algebraic audit, not a new checked Lean cut or claim about nondivisible
width103 entries.

The literal `UniformGlobal` build would otherwise need these missing
objects on the accepted strict path: `UniformGlobal`, `PacketMultiBalanced`,
`PacketMultiBudget`, `PacketStarArithmetic`, `PacketDivisible`,
`PacketCanonical`, `PacketPrimary`, `PacketReserve`, `PacketPrefix`.
No rebuild of them was launched.

Exact ancestry source files:
`h3-third-legacy-exact/src/MidSpareCritical.lean:9` (Slice);
`h3-publish-0243/Verified/OfficialAfterAllPencilSpare0243/OfficialAfterAllPencilSpare0243.lean:6–15`
(two orientations and the consuming Valid);
`h3-g9-third-exact/src/OfficialAfterAllBoundaryMatching0702.lean:17–20`
(the following cumulative equivalence); and
`h3-publish-1703/Endpoints/G29PilotScope1703.lean`,
whose unfolding of the already accepted D7 ancestor explicitly retains
`allPencilSpareHit0243`. P21 adds later scopes without discarding it.
