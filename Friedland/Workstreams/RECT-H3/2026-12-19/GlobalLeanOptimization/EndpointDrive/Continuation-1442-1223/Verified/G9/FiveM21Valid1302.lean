import FiveM21Grid1302
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveM21Hit1302 : Scope := fun a b c=>a=5∧b=42∧c=47

theorem valid_fiveM21_1302 : Valid fiveM21Hit1302 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 42 47 (expected 5 42 47)
  rw [show expected 5 42 47=108 by decide]
  exact FiveM21Plan1302.grid_5_42_47_1302

#print axioms valid_fiveM21_1302
end RectangularH3.Backwards107
