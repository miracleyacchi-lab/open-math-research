import ResidualWaveFour
import FourEven

/-! The entire even second-normal layer is now outside the Lean residual. -/
namespace RectangularH3

def NeedsWaveFourEven (a b c : ℕ) : Prop :=
  NeedsWaveFour a b c ∧ (deficit a b c = L a b+2 → ¬ Even (a+b))

theorem exact_iff_needsWaveFourEven : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsWaveFourEven a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro h
    apply exact_iff_needsWaveFour.mpr
    intro a b c hs hr
    by_cases he : deficit a b c = L a b+2 ∧ Even (a+b)
    · exact Four.even_grid hs he.1 he.2
    · exact h a b c hs ⟨hr,fun hE hp => he ⟨hE,hp⟩⟩

#print axioms exact_iff_needsWaveFourEven
end RectangularH3
