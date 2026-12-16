import BoundaryPlateau
import BinaryFour
import ShortPlanes
import SliceBudget

/-!
# Exact residual after already-verified geometric regions

The equivalence below removes several genuine witness families from the
remaining official goal. It is neither a proof of the right-hand side nor
a claim that this formal residual is the paper's mathematical complement:
some paper-proved regions have not yet been formalized.
-/

namespace RectangularH3

def NeedsH3 (a b c : Nat) : Prop :=
  L a b < deficit a b c ∧
  expected a b c < sliceCount a b (sliceOwners a c (expected a b c)) ∧
  (a = 4 → 6 < b ∧ L a b ≤ c)

/-- Partial formalization of actual long and short regions; the only
remaining input is a witness on the stated residual, not original-region
inputs that have already been proved. -/
theorem exact_iff_needsH3 : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsH3 a b c → GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro hf
    apply exact_iff_grid.mpr
    intro a b c hs
    by_cases ht : deficit a b c ≤ L a b
    · exact Boundary.strict_terminal_grid hs ht
    by_cases hw : sliceCount a b (sliceOwners a c (expected a b c)) ≤ expected a b c
    · exact grid_of_slice_budget hs.ordered₁ (Nat.zero_lt_of_lt hs.ordered₂) hw
    by_cases ha : a = 4
    · subst a
      by_cases hb : b ≤ 6
      · exact grid_four_through_six b c hs hb
      · by_cases hc : c < L 4 b
        · exact ShortPlanes.four_short_grid b c hs.ordered₁ hs.ordered₂ hc
        · exact hf 4 b c hs ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
    · exact hf a b c hs ⟨by omega, by omega, fun e => False.elim (ha e)⟩

/-- An eventual strict proof on the residual also yields the whole inclusive
range, including the previously separate equality. -/
theorem inclusive_of_needsH3
    (h : ∀ a b c, Strict a b c → NeedsH3 a b c → GridSpan a b c (expected a b c))
    {a b c : Nat} (hi : Inclusive a b c) : GridSpan a b c (expected a b c) :=
  Boundary.inclusive_of_exact (exact_iff_needsH3.mpr h) hi

#print axioms exact_iff_needsH3
#print axioms inclusive_of_needsH3

end RectangularH3
