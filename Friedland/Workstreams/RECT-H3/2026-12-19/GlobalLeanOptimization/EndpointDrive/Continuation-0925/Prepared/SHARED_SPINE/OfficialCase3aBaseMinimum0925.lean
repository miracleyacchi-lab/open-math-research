import Case3aLocalStandardMinimum0925
import Case3aRootReduction0848

namespace RectangularH3.Backwards107

theorem valid_case3a_high_base_minimum_0925 : Valid sharedSpineCase3aHighHit0848 :=
  case3a_local_grid_minimum_0925

theorem official_case3a_high_base_minimum_0925 :
    H3Exact ↔ Ends scopeAfterCase3aHigh0848 :=
  official_case3a_high_reduce_0848 valid_case3a_high_base_minimum_0925

#print axioms valid_case3a_high_base_minimum_0925
#print axioms official_case3a_high_base_minimum_0925
end RectangularH3.Backwards107
