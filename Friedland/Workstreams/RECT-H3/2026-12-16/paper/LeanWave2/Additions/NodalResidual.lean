import RefinedResidual
import NodalPlateau

/-! The nodal geometry eliminates the penultimate plateau throughout the
strictly admissible parameter domain. -/
namespace RectangularH3

def NeedsNodalH3 (a b c : Nat) : Prop :=
  NeedsRefinedH3 a b c ∧ L a b + 1 < deficit a b c

theorem exact_iff_needsNodalH3 : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsNodalH3 a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro h
    apply exact_iff_needsRefinedH3.mpr
    intro a b c hs hr
    by_cases hx : deficit a b c ≤ L a b + 1
    · exact Nodal.penultimate_grid hs hx
    · exact h a b c hs ⟨hr,by omega⟩

#print axioms exact_iff_needsNodalH3

end RectangularH3
