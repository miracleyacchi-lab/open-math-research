import NormalSum

namespace RectangularH3.SmallDeficit
open scoped BigOperators

/-- V18 §7.23 on the original arm cells. Columns outside the selected
span are a faithful detector of each admissible row component. First
isolate these disjoint outside cells in the relation; then isolate the
remaining private column components. No shared cell is duplicated. -/
theorem shared_arm_direct2258
    {I A B F : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid F]
    (u : I → (I ⊕ A) → (I ⊕ B) → F)
    (hsupport : ∀ i p q, p ≠ Sum.inl i → q ≠ Sum.inl i → u i p q = 0)
    (hdetect : ∀ i, (∀ q : B, u i (.inl i) (.inr q) = 0) →
      ∀ q, u i (.inl i) q = 0)
    (hzero : ∀ p q, (∑ i, u i p q) = 0) :
    ∀ i, u i = 0 := by
  have hrow (i : I) (q : I ⊕ B) : u i (.inl i) q = 0 := by
    apply hdetect i
    intro q
    have hsum : (∑ j, u j (.inl i) (.inr q)) = u i (.inl i) (.inr q) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact hsupport j _ _ (fun h => hji (Sum.inl.inj h.symm)) (by intro h; cases h)
      · simp
    exact hsum.symm.trans (hzero _ _)
  intro i
  funext p q
  change u i p q = 0
  by_cases hp : p = Sum.inl i
  · rw [hp]
    exact hrow i q
  by_cases hq : q = Sum.inl i
  · rw [hq]
    have hsum : (∑ j, u j p (.inl i)) = u i p (.inl i) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        by_cases hj : p = Sum.inl j
        · rw [hj]
          exact hrow j _
        · exact hsupport j _ _ hj (fun h => hji (Sum.inl.inj h.symm))
      · simp
    exact hsum.symm.trans (hzero _ _)
  · exact hsupport i p q hp hq

#print axioms shared_arm_direct2258
end RectangularH3.SmallDeficit
