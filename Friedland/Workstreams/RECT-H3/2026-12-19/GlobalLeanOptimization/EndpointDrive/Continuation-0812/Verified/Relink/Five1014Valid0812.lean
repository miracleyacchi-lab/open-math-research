import Five1014XorGrid0812
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def five1014Hit0812 : Scope := fun a b c => a=5 ∧ b=10 ∧ c=14

theorem valid_five1014_0812 : Valid five1014Hit0812 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 10 14 (expected 5 10 14)
  rw [show expected 5 10 14 = 26 by decide]
  exact Five1014Physical0812.grid_5_10_14_0812

#print axioms valid_five1014_0812
end RectangularH3.Backwards107
