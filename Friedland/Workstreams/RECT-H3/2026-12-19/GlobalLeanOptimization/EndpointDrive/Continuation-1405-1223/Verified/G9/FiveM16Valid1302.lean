import FiveM16Grid1302
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveM16Hit1302 : Scope := fun a b c=>a=5∧b=32∧c=37

theorem valid_fiveM16_1302 : Valid fiveM16Hit1302 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 32 37 (expected 5 32 37)
  rw [show expected 5 32 37=83 by decide]
  exact FiveM16Plan1302.grid_5_32_37_1302

#print axioms valid_fiveM16_1302
end RectangularH3.Backwards107
