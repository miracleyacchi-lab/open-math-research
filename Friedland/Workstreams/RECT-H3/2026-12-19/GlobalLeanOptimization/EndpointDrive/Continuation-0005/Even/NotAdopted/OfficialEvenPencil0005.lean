import OfficialMixedD2Literal2342
import EvenPencilGate0005

namespace RectangularH3.Backwards107
open ShortPencil.Wide

def evenPencilActualHit0005 (a b c : ℕ) : Prop :=
  let r := expected a b c
  EvenPencilGate0005 a b c r ∨ EvenPencilGate0005 a c b r ∨ EvenPencilGate0005 b c a r

theorem valid_even_pencil_actual_0005 : Valid evenPencilActualHit0005 := by
  rintro a b c _ (h|h|h)
  · exact grid_even_pencil_gate_0005 h
  · exact Boundary.Matching.swap_last (grid_even_pencil_gate_0005 h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (grid_even_pencil_gate_0005 h))

abbrev scopeAfterEvenPencil0005 := afterHit scopeAfterMixedD2Literal2342 evenPencilActualHit0005

theorem official_after_even_pencil_0005 : H3Exact ↔ Ends scopeAfterEvenPencil0005 :=
  official_after_mixed_d2_literal_2342.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_even_pencil_actual_0005)).trans all_iff_ends)

#print axioms valid_even_pencil_actual_0005
#print axioms official_after_even_pencil_0005
end RectangularH3.Backwards107
