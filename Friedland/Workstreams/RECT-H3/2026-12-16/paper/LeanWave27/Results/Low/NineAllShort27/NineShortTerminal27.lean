import NineEvenShort25
import Nine51Closed26

namespace RectangularH3.SubmissionWave26
open SubmissionWave16 SubmissionWave17 SubmissionWave19 SubmissionWave21
  SubmissionWave23 SubmissionWave25 ShortPencil

theorem nine_roster_closed26 : SeedList 9 nine_final_list23 :=
  nineTwo25_iff23.mpr (nineTwo25_literal.mpr
    ⟨Split26.grid_9_25_29_route, Split26.grid_9_51_52⟩)

theorem nine_seed_empty26 :
    SeedList 9 nine_final_list23 ↔ SeedList 9 [] := by
  constructor
  · intro _ _ _ h; simp at h
  · intro _; exact nine_roster_closed26

/-- Every strict short third-axis case in the official nine-row region. -/
theorem nine_all_short26 {b c : ℕ} (hs : Strict 9 b c) (hc : c ≤ L 9 b) :
    GridSpan 9 b c (expected 9 b c) :=
  NineFinal.short9_from_outstanding hs hc
    (nine18_exact.mpr ((Wide.seed_iff _ _).mpr ((odd_seed_iff _ _).mpr
      (nine_final_iff21.mpr (nine_final_iff23.mpr nine_roster_closed26)))))

theorem nine_odd_four_all26 : NineOddBand 4 :=
  nine_odd_gap4_iff25.mpr Split26.grid_9_25_29_route

#print axioms nine_seed_empty26
#print axioms nine_all_short26
#print axioms nine_odd_four_all26
end RectangularH3.SubmissionWave26
