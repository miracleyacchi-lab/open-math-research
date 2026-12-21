import OfficialOddPencil2320
import PencilMatchingGate2342

namespace RectangularH3.Backwards107
open ShortPencil.Wide

def mixedPencilActualHit2342 (a b c : ℕ) : Prop :=
  let r := expected a b c
  MixedThreeGate2342 a b c r ∨ MixedThreeGate2342 a c b r ∨ MixedThreeGate2342 b c a r

theorem valid_mixed_pencil_actual_2342 : Valid mixedPencilActualHit2342 := by
  rintro a b c _ (h|h|h)
  · exact grid_mixed_three_gate_2342 h
  · exact Boundary.Matching.swap_last (grid_mixed_three_gate_2342 h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (grid_mixed_three_gate_2342 h))

abbrev scopeAfterMixedThree2342 := afterHit scopeAfterOddPencil2320 mixedPencilActualHit2342

theorem official_after_mixed_three_2342 : H3Exact ↔ Ends scopeAfterMixedThree2342 :=
  official_after_odd_pencil_2320.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_mixed_pencil_actual_2342)).trans all_iff_ends)

#print axioms valid_mixed_pencil_actual_2342
#print axioms official_after_mixed_three_2342
end RectangularH3.Backwards107
