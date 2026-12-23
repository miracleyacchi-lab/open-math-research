import FiveM12Grid1225
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveM12Hit1225 : Scope := fun a b c=>a=5∧b=24∧c=29

theorem valid_fiveM12_1225 : Valid fiveM12Hit1225 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 24 29 (expected 5 24 29)
  rw [show expected 5 24 29=63 by decide]
  exact FiveM12Plan1225.grid_5_24_29_1225

#print axioms valid_fiveM12_1225
end RectangularH3.Backwards107
