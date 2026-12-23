import FiveM13Grid1225
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveM13Hit1225 : Scope := fun a b c=>a=5∧b=26∧c=31

theorem valid_fiveM13_1225 : Valid fiveM13Hit1225 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 26 31 (expected 5 26 31)
  rw [show expected 5 26 31=68 by decide]
  exact FiveM13Plan1225.grid_5_26_31_1225

#print axioms valid_fiveM13_1225
end RectangularH3.Backwards107
