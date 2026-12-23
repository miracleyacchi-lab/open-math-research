import Five1216XorGrid0853
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def five1216Hit0853 : Scope := fun a b c => a=5 ∧ b=12 ∧ c=16

theorem valid_five1216_0853 : Valid five1216Hit0853 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 12 16 (expected 5 12 16)
  rw [show expected 5 12 16 = 31 by decide]
  exact Five1216Physical0853.grid_5_12_16_0853

#print axioms valid_five1216_0853
end RectangularH3.Backwards107
