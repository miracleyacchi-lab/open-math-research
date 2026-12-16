import ResidualEvenFour
import BinaryThroughEight

/-! The exact remaining proposition after all new verified branches. -/
namespace RectangularH3

def NeedsWaveFourFinal (a b c : ℕ) : Prop :=
  NeedsWaveFourEven a b c ∧ 8 < b

theorem exact_iff_needsWaveFourFinal : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsWaveFourFinal a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro h
    apply exact_iff_needsWaveFourEven.mpr
    intro a b c hs hr
    by_cases hb : b ≤ 8
    · exact grid_through_eight a b c hs hb
    · exact h a b c hs ⟨hr,by omega⟩

#print axioms exact_iff_needsWaveFourFinal
end RectangularH3
