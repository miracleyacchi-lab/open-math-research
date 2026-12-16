import NodalResidual
import OddFinal

/-! Remove the entire diagonal from the genuinely unproved Lean residual. -/
namespace RectangularH3

def NeedsOffDiagonal (a b c : ℕ) : Prop :=
  NeedsNodalH3 a b c ∧ c ≠ L a b

theorem exact_iff_needsOffDiagonal : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsOffDiagonal a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro h
    apply exact_iff_needsNodalH3.mpr
    intro a b c hs hr
    by_cases hc : c = L a b
    · exact ShortJoint.diagonal_all ((by decide : 3 ≤ 4).trans hs.first)
        (((by decide : 3 ≤ 4).trans hs.first).trans hs.ordered₁) hc
    · exact h a b c hs ⟨hr,hc⟩

#print axioms exact_iff_needsOffDiagonal
end RectangularH3
