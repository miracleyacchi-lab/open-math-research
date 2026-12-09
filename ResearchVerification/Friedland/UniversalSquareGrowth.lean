import ResearchVerification.Friedland.OddEvenOrdinaryGrowth
import ResearchVerification.Friedland.OddMixedGrowth

/-! Universal odd width growth: split only the parity of the number
of ordinary old coordinates. Combine with the already compiled even
width step to give a single exact anchor-reduction interface. -/

namespace ResearchVerification.Friedland.UniversalSquareGrowth

open SquareWidthAnchors

theorem odd_width_step (s m : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hr : expected (2*s+1) (m+2)=expected (2*s+1) m+(2*s+1))
    (hb : BoundedSquare (2*s+1) m) : BoundedSquare (2*s+1) (m+2) := by
  let n := (m-s)/2
  by_cases h : m-s=2*n
  · exact OddEvenOrdinaryGrowth.width_step s m n hs hm h hr hb
  · have ho : m-s=2*n+1 := by dsimp [n] at h ⊢; omega
    exact OddMixedGrowth.odd_ordinary_step s m n hs hm ho hr hb

/-- Exact width-two growth for every allowed first axis >=4 other
than 5 and 6 (7 is also included, though handled separately upstream). -/
theorem width_step (a m : ℕ) (ha : 4 ≤ a) (ha5 : a ≠ 5)
    (hm : a ≤ m) (hr : expected a (m+2)=expected a m+a)
    (hb : BoundedSquare a m) : BoundedSquare a (m+2) := by
  by_cases h : a%2=0
  · obtain ⟨s,rfl⟩ : ∃ s, a=2*s := ⟨a/2,by omega⟩
    exact EvenSquareGrowth.even_width_step s m (by omega) hm hr hb
  · obtain ⟨s,rfl⟩ : ∃ s, a=2*s+1 := ⟨a/2,by omega⟩
    exact odd_width_step s m (by omega) hm hr hb

/-- The exact registered H2 reduces solely to the anchor statements
at every allowed first dimension, with all width growth discharged.
The anchor hypotheses remain explicit and are not a claimed proof. -/
theorem literal_h2_of_anchors
    (hseed : ∀ a m, 4 ≤ a → a ≠ 5 → a ≠ 6 → a ≠ 7 →
      Anchor a m → m ≤ a+a*(a-2)*(a-2)+1 → BoundedSquare a m) :
    ∀ a m : ℕ, 3 ≤ a → a ≤ m → m<(a-1)*(m-1) →
      (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
      a ≠ 5 → a ≠ 6 → a ≠ 7 → BoundedSquare a m := by
  apply literal_h2_of_finite_anchors hseed
  intro a m ha h5 _ _ hm hr hb
  exact width_step a m ha h5 hm hr hb

#print axioms odd_width_step
#print axioms width_step
#print axioms literal_h2_of_anchors

end ResearchVerification.Friedland.UniversalSquareGrowth
