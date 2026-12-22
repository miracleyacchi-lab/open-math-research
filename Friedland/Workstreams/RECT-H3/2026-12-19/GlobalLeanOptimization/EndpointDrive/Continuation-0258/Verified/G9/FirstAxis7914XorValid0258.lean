import FirstAxis7914XorGrid0258
import ThirdOfficialAfterRestored387Ends

namespace RectangularH3.Backwards107

def noncyclic7914Hit0258 : Scope := fun a b c => a=7 ∧ b=9 ∧ c=14

theorem valid_noncyclic7914_0258 : Valid noncyclic7914Hit0258 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 7 9 14 (expected 7 9 14)
  rw [show expected 7 9 14 = 32 by decide]
  exact Noncyclic79140258.grid_7914

#print axioms valid_noncyclic7914_0258
end RectangularH3.Backwards107
