import FiveM10Grid1225
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveM10Hit1225 : Scope := fun a b c=>a=5∧b=20∧c=25

theorem valid_fiveM10_1225 : Valid fiveM10Hit1225 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 20 25 (expected 5 20 25)
  rw [show expected 5 20 25=53 by decide]
  exact FiveM10Plan1225.grid_5_20_25_1225

#print axioms valid_fiveM10_1225
end RectangularH3.Backwards107
