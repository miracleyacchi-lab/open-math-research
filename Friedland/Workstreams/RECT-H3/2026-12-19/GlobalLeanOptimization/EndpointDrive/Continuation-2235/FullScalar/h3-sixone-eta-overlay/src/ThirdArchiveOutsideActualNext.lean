import ThirdArchiveOutsideBoundsNext
import ThirdFourAllAxisActualNext
import ArchiveSixEightGapThreeRoutes104PrefixNext
import ArchiveFiveSmallThirdRoutes106PrefixNext
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import Mathlib.Tactic.IntervalCases

namespace RectangularH3.Backwards107
open Split26 SplitRoute26

theorem third_archive_outside_actual_next {a b : ℕ} (ha : 4≤a) (hab : a≤b)
    (h : a=4 ∨ deficit a b (a+b+1)≤a+b-2+6) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  rcases third_archive_outside_five_forms_next ha hab h with rfl | ⟨rfl,hb⟩ | ⟨rfl,rfl⟩
  · exact third_gap_axis4_actual_next hab
  · interval_cases b
    · exact grid_of_realized (route_sound small_realized route_5_5_11)
    · exact grid_of_realized (route_sound small_realized route_5_6_12)
    · exact grid_of_realized (route_sound small_realized route_5_7_13)
    · exact grid_of_realized (route_sound small_realized route_5_8_14)
  · exact grid_of_realized (route_sound small_realized route_6_6_13)
#print axioms third_archive_outside_actual_next
end RectangularH3.Backwards107
