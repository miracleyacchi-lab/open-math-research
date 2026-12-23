import FourB9Grid1059
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107
def fourB9C15MultirowHit1059 : Scope := fun a b c=>a=4 ∧ b=9 ∧ c=15

theorem valid_four_b9_c15_multirow1059 : Valid fourB9C15MultirowHit1059 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 4 9 15 (expected 4 9 15)
  rw [show expected 4 9 15=21 by decide +kernel]
  exact RectangularH3.Four.Multirow.grid_four_b9_c15_multirow1059

#print axioms valid_four_b9_c15_multirow1059
end RectangularH3.Backwards107
