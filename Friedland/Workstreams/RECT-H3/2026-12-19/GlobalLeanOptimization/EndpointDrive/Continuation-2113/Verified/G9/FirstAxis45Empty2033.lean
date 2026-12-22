import FirstAxis447CutPureRoster1858
namespace RectangularH3.Backwards107

/-- All strict widths at (4,5) are already removed by the accepted
matching, Spare, and second-deficit cuts, without a new witness. -/
theorem first_axis_45_scope_empty2033 {c : ℕ}
    (hs : Strict 4 5 c) (hp : scopeAfterFirstAxis4471858 4 5 c) : False := by
  have h0 : scopeAfterP38WideG9Centered1571818 4 5 c := hp.1.1.1.1
  have h38 := ((g9_wide_budget_native_scope_exact1818 hs).mp h0).1
  have hmin : 5 < c := hs.ordered₂
  have hmax : c < 12 := hs.upper
  have h37 := h38.1
  have hMatch : afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702 4 5 c :=
      h37.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hc : c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · apply hMatch.2.2
    unfold allBoundaryMatchingHit0702 Boundary.Matching.Covers
    right; left
    unfold Boundary.Matching.Gate Boundary.Matching.maxOwners L
    decide +kernel
  · apply hMatch.2.2
    unfold allBoundaryMatchingHit0702 Boundary.Matching.Covers
    right; left
    unfold Boundary.Matching.Gate Boundary.Matching.maxOwners L
    decide +kernel
  · exact no_second_deficit_after_g29_and_d2_both_0203 hs h38 (by decide +kernel)
  · apply hMatch.1.2.2
    unfold allPencilSpareHit0243
    right; left
    unfold Packet.Multi.Spare.Slice L
    decide +kernel
  · apply hMatch.1.2.2
    unfold allPencilSpareHit0243
    right; left
    unfold Packet.Multi.Spare.Slice L
    decide +kernel
  · apply hMatch.2.2
    unfold allBoundaryMatchingHit0702 Boundary.Matching.Covers
    left
    unfold Boundary.Matching.Gate Boundary.Matching.maxOwners L
    decide +kernel

#print axioms first_axis_45_scope_empty2033
end RectangularH3.Backwards107
