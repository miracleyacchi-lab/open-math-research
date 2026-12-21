import Case3aD7AllColours1031
import Case3aLowRoute
import OfficialAfterThirdWingA17Fourth1015

namespace RectangularH3.Backwards107

def case3aD7FixedRankHit1031 (a b c : ℕ) : Prop :=
  a = 13 ∧ b = 36 ∧ c ≤ 360 ∧ expected a b c = 414

theorem valid_case3a_d7_fixed_rank_1031 : Valid case3aD7FixedRankHit1031 := by
  intro a b c _ h
  rcases h with ⟨rfl,rfl,hc,hr⟩
  exact case3a_from_fixed_rank_endpoint hc hr Case3aD7.grid_13_36_360_1031

/-- This notation keeps the live root as an explicit input so that the
after-D9 consumer uses the accepted current root rather than an old fork. -/
theorem official_add_case3a_d7_fixed_rank_1031 {P : Scope}
    (root : H3Exact ↔ Ends P) :
    H3Exact ↔ Ends (afterHit P case3aD7FixedRankHit1031) :=
  root.trans ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_d7_fixed_rank_1031)).trans all_iff_ends)

#print axioms valid_case3a_d7_fixed_rank_1031
end RectangularH3.Backwards107
