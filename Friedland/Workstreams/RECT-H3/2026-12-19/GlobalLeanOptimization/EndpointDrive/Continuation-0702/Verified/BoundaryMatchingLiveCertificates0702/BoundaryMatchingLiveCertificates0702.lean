import OfficialAfterAllBoundaryMatching0702
import G29ResidualAfterPencilSpare0702

namespace RectangularH3.Backwards107

theorem g29_not_boundary_matching_0702 : ¬ allBoundaryMatchingHit0702 25 47 75 := by
  unfold allBoundaryMatchingHit0702 Boundary.Matching.Covers Boundary.Matching.Gate
    Boundary.Matching.maxOwners
  decide

theorem band_window0_not_boundary_matching_0702 : ¬ allBoundaryMatchingHit0702 13 13 95 := by
  unfold allBoundaryMatchingHit0702 Boundary.Matching.Covers Boundary.Matching.Gate
    Boundary.Matching.maxOwners
  decide

theorem g29_still_required_after_boundary_matching_0702
    (h : Ends (afterHit scopeAfterAllPencilSpare0702 allBoundaryMatchingHit0702)) :
    GridSpan 25 47 75 608 := by
  rw [← g29_fixed_rank_0024]
  exact h 25 47 75 g29_fixed_strict_0024
    ⟨g29_in_scope_after_all_pencil_spare_0702, g29_fixed_cap_0024 _,
      g29_not_boundary_matching_0702⟩ (g29_fixed_cap_0024 _)

#print axioms g29_not_boundary_matching_0702
#print axioms band_window0_not_boundary_matching_0702
#print axioms g29_still_required_after_boundary_matching_0702
end RectangularH3.Backwards107
