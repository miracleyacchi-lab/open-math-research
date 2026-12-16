import BoundaryPlateau
import BinarySmall
import ShortPlanes
import ShortEven
import SliceBudget

/-!
# Official target after removing all verified regions of this wave
The right-hand side is still open in Lean; the equivalence does not assume
that its remaining instances have been constructed.
-/

namespace RectangularH3

def NeedsRefinedH3 (a b c : Nat) : Prop :=
  6 < b ∧
  L a b < deficit a b c ∧
  expected a b c < sliceCount a b (sliceOwners a c (expected a b c)) ∧
  (a = 4 → L a b ≤ c) ∧
  (c = L a b → ¬ Even a ∧ ¬ Even b)

theorem exact_iff_needsRefinedH3 : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsRefinedH3 a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro hf
    apply exact_iff_grid.mpr
    intro a b c hs
    by_cases hb : b ≤ 6
    · exact grid_through_six a b c hs hb
    by_cases ht : deficit a b c ≤ L a b
    · exact Boundary.strict_terminal_grid hs ht
    by_cases hw : sliceCount a b (sliceOwners a c (expected a b c)) ≤ expected a b c
    · exact grid_of_slice_budget hs.ordered₁ (Nat.zero_lt_of_lt hs.ordered₂) hw
    have hshort : (a = 4 ∧ c < L a b) → GridSpan a b c (expected a b c) := by
      rintro ⟨rfl,hc⟩
      exact ShortPlanes.four_short_grid b c hs.ordered₁ hs.ordered₂ hc
    by_cases hc : a = 4 ∧ c < L a b
    · exact hshort hc
    have ha₂ : 2 ≤ a := Nat.le_trans (by decide : 2 ≤ 4) hs.first
    by_cases he : c = L a b ∧ (Even a ∨ Even b)
    · exact ShortJoint.diagonal_grid ha₂ (ha₂.trans hs.ordered₁) he.2 he.1
    exact hf a b c hs ⟨by omega, by omega, by omega, fun ha => by omega, fun eq => ⟨
      fun h => he ⟨eq,Or.inl h⟩, fun h => he ⟨eq,Or.inr h⟩⟩⟩

theorem inclusive_of_needsRefinedH3
    (h : ∀ a b c, Strict a b c → NeedsRefinedH3 a b c → GridSpan a b c (expected a b c))
    {a b c : Nat} (hi : Inclusive a b c) : GridSpan a b c (expected a b c) :=
  Boundary.inclusive_of_exact (exact_iff_needsRefinedH3.mpr h) hi

#print axioms exact_iff_needsRefinedH3
#print axioms inclusive_of_needsRefinedH3

end RectangularH3
