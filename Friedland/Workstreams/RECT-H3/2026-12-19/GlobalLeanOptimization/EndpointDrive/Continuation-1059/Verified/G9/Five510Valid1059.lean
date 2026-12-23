import Five510XorGrid1059
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def five510Hit1059 : Scope := fun a b c => a=5 ∧ b=5 ∧ c=10

theorem valid_five510_1059 : Valid five510Hit1059 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 5 10 (expected 5 5 10)
  rw [show expected 5 5 10 = 14 by decide]
  exact Five510Physical1059.grid_5_5_10_1059

#print axioms valid_five510_1059
end RectangularH3.Backwards107
