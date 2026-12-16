import RemainingWaveThree
import PencilPlateau

/-! Also subtract the checked analytic part of the next excess layer. -/
namespace RectangularH3

def PencilBand (a b c : Nat) : Prop :=
  deficit a b c = L a b+2 ∧ Even (a+b) ∧ a+4 ≤ b ∧ b ≠ 3*a-2

def NeedsAfterPencils (a b c : Nat) : Prop :=
  NeedsWaveThree a b c ∧ ¬ PencilBand a b c

theorem exact_iff_needsAfterPencils : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsAfterPencils a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro h
    apply exact_iff_needsWaveThree.mpr
    intro a b c hs hp
    classical
    by_cases he : PencilBand a b c
    · exact Packing.normal_two_even_grid hs he.1 he.2.1 he.2.2.1 he.2.2.2
    · exact h a b c hs ⟨hp,he⟩

#print axioms exact_iff_needsAfterPencils
end RectangularH3
