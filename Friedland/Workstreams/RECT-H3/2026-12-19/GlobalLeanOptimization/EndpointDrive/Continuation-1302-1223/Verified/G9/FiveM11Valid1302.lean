import FiveM11Grid1302
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveM11Hit1302 : Scope := fun a b c=>a=5∧b=22∧c=27

theorem valid_fiveM11_1302 : Valid fiveM11Hit1302 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 22 27 (expected 5 22 27)
  rw [show expected 5 22 27=58 by decide]
  exact FiveM11Plan1302.grid_5_22_27_1302

#print axioms valid_fiveM11_1302
end RectangularH3.Backwards107
