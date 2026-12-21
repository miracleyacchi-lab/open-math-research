import Case3aLocalAbstract0848
import Case3aComplexFtaMinimum0925
import OfficialAfterThirdWingA17Second0925

namespace RectangularH3.Backwards107

theorem valid_case3a_high_minimum_0925 : Valid sharedSpineCase3aHighHit0848 :=
  @case3a_local_grid_abstract_0848 case3a_complex_alg_closed_minimum_0925

theorem official_case3a_high_minimum_0925 :
    H3Exact ↔ Ends scopeAfterCase3aHigh0848 :=
  official_case3a_high_reduce_0848 valid_case3a_high_minimum_0925

theorem official_after_a17_and_case3a_high_0925 :
    H3Exact ↔ Ends (afterHit (afterHit scopeAfterThirdWingA17First0925
      thirdWingA17SecondHit0925) sharedSpineCase3aHighHit0848) :=
  official_after_third_wing_a17_second_ends_0925.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_high_minimum_0925)).trans all_iff_ends)

#print axioms valid_case3a_high_minimum_0925
#print axioms official_case3a_high_minimum_0925
#print axioms official_after_a17_and_case3a_high_0925
end RectangularH3.Backwards107
