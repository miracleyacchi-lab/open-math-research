import FiveM15Grid1225
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveM15Hit1225 : Scope := fun a b c=>a=5∧b=30∧c=35

theorem valid_fiveM15_1225 : Valid fiveM15Hit1225 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 30 35 (expected 5 30 35)
  rw [show expected 5 30 35=78 by decide]
  exact FiveM15Plan1225.grid_5_30_35_1225

#print axioms valid_fiveM15_1225
end RectangularH3.Backwards107
