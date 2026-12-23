import FourB9C17Grid1225
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107
def fourB9C17MultirowHit1225 : Scope := fun a b c=>a=4 ∧ b=9 ∧ c=17

theorem valid_four_b9_c17_multirow1225 : Valid fourB9C17MultirowHit1225 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 4 9 17 (expected 4 9 17)
  rw [show expected 4 9 17=22 by decide +kernel]
  exact RectangularH3.Four.Multirow.grid_four_b9_c17_multirow1225

#print axioms valid_four_b9_c17_multirow1225
end RectangularH3.Backwards107
