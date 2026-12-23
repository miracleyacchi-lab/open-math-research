import Five812XorGrid0853
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def five812Hit0853 : Scope := fun a b c => a=5 ∧ b=8 ∧ c=12

theorem valid_five812_0853 : Valid five812Hit0853 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 8 12 (expected 5 8 12)
  rw [show expected 5 8 12 = 21 by decide]
  exact Five812Physical0853.grid_5_8_12_0853

#print axioms valid_five812_0853
end RectangularH3.Backwards107
