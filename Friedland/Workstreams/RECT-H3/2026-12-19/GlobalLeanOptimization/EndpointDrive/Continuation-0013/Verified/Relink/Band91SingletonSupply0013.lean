import Band91AllFourBlocks2333

namespace RectangularH3.Backwards107

/-- This is the literal singleton scope used by the eventual official cut. -/
def band91Hit0013 (a b c : Nat) : Prop := a = 13 ∧ b = 13 ∧ c = 91

/-- Definitional expansion of the original `Valid`, not a duplicate
definition. The native consumer checks the definitional equality at the
original `Valid` type, without importing the old root in this file. -/
theorem band91_singleton_grid_supply0013 :
    ∀ {a b c : Nat}, Strict a b c → band91Hit0013 a b c →
      GridSpan a b c (expected a b c) := by
  rintro a b c _ ⟨rfl,rfl,rfl⟩
  rw [show expected 13 13 91 = 134 by decide +kernel]
  exact RectangularH3.LowDeficit.BAND.band91_grid2333

#print axioms band91_singleton_grid_supply0013

end RectangularH3.Backwards107
