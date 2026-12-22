import FirstAxis447CutPureRoster1858

namespace RectangularH3.Backwards107

/-- There is no residual endpoint at first two dimensions (4,4). This is
a consequence of the *existing* closed D2, matching and 447 cuts, not a
new grid claim or an extra official reduction. -/
theorem first_axis_44_scope_empty1949 {c : ℕ}
    (hs : Strict 4 4 c) (hp : scopeAfterFirstAxis4471858 4 4 c) : False := by
  have h0 : scopeAfterP38WideG9Centered1571818 4 4 c := hp.1.1.1.1
  have h38 := ((g9_wide_budget_native_scope_exact1818 hs).mp h0).1
  have hmin : 4 < c := hs.ordered₂
  have hmax : c < 9 := hs.upper
  have hc : c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact no_second_deficit_after_g29_and_d2_both_0203 hs h38 (by decide +kernel)
  · exact no_second_deficit_after_g29_and_d2_both_0203 hs h38 (by decide +kernel)
  · exact hp.2.2 rfl
  · have h37 := h38.1
    have hMatch : afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702 4 4 8 :=
      h37.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hm : allBoundaryMatchingHit0702 4 4 8 := by
      unfold allBoundaryMatchingHit0702 Boundary.Matching.Covers
      left
      unfold Boundary.Matching.Gate Boundary.Matching.maxOwners L
      decide +kernel
    exact hMatch.2.2 hm

#print axioms first_axis_44_scope_empty1949
end RectangularH3.Backwards107
