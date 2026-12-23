import FiveM18Grid1140
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.Backwards107

def fiveM18Hit1140 : Scope := fun a b c=>a=5∧b=36∧c=41

theorem valid_fiveM18_1140 : Valid fiveM18Hit1140 := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  change GridSpan 5 36 41 (expected 5 36 41)
  rw [show expected 5 36 41=93 by decide]
  exact FiveM18Plan1140.grid_5_36_41_1140

#print axioms valid_fiveM18_1140
end RectangularH3.Backwards107
