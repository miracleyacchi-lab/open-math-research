import OfficialSmallSecond2320
import PencilOddGate2320

namespace RectangularH3.Backwards107
open ShortPencil.Wide

def oddPencilActualHit2320 (a b c : ℕ) : Prop :=
  let r := expected a b c
  OddGate2320 a b c r ∨ OddGate2320 a c b r ∨ OddGate2320 b c a r

theorem valid_odd_pencil_actual_2320 : Valid oddPencilActualHit2320 := by
  rintro a b c _ (h|h|h)
  · exact grid_odd_gate_2320 h
  · exact Boundary.Matching.swap_last (grid_odd_gate_2320 h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (grid_odd_gate_2320 h))

abbrev scopeAfterOddPencil2320 := afterHit scopeAfterSmallSecond2320 oddPencilActualHit2320

theorem official_after_odd_pencil_2320 : H3Exact ↔ Ends scopeAfterOddPencil2320 :=
  official_after_small_second_2320.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_odd_pencil_actual_2320)).trans all_iff_ends)

#print axioms valid_odd_pencil_actual_2320
#print axioms official_after_odd_pencil_2320
end RectangularH3.Backwards107
