import ResearchVerification.Friedland.UniversalSquareGrowth
import ResearchVerification.Friedland.FourSliceReused

/-! Exact equivalence between registered square H2 and its remaining
anchors. Axes 3 and 4 have unconditional proofs. All other admissible
axes are >=8. The statement retains the original witness order,
rank, and grid through BoundedSquare. The anchor assertion is NOT
proved by this equivalence. -/

namespace ResearchVerification.Friedland.H2AnchorEquivalence

open SquareWidthAnchors

def H2Exact : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 → BoundedSquare a m

def RemainingAnchors : Prop :=
  ∀ a m : ℕ, 8 ≤ a → Anchor a m →
    m ≤ a+a*(a-2)*(a-2)+1 → BoundedSquare a m

/-- The exact original H2 is equivalent to the remaining anchor
assertion, without additional genericity or rank assumptions. -/
theorem exact_equivalence : H2Exact ↔ RemainingAnchors := by
  constructor
  · intro h a m ha hs _
    have hm := hs.1
    have hmul : 2*(m-1) ≤ (a-1)*(m-1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hc : m < (a-1)*(m-1) := by omega
    have he (p : ℕ) : (a,m,m) ≠ (3,2*p+1,2*p+1) := by
      intro H
      have H' := congrArg Prod.fst H
      omega
    exact h a m (by omega) hm hc he (by omega) (by omega) (by omega)
  · intro h
    apply UniversalSquareGrowth.literal_h2_of_anchors
    intro a m ha h5 h6 h7 hs hbound
    by_cases h4 : a=4
    · subst a
      exact FourSliceReused.official_four m (by have H := hs.1; omega)
    · exact h a m (by omega) hs hbound

#print axioms exact_equivalence

end ResearchVerification.Friedland.H2AnchorEquivalence
