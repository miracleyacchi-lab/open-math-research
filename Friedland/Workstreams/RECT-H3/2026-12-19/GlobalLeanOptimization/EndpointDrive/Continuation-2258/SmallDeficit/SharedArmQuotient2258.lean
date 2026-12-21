import SharedArmDirect2258

namespace RectangularH3.SmallDeficit
open scoped BigOperators

/-- Perform the §7.23 no-collision step after projecting each row to the
quotient by its actual row projection. The selected bank excludes the
own label, and quotient identities are for the same admissible rows. -/
theorem shared_arm_direct_of_quotient2258
    {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (u : I → (I ⊕ A) → (I ⊕ B) → ℂ)
    (Q : ∀ i, {j : I // j ≠ i} → V i) (R : ∀ i, B → V i)
    (hsupport : ∀ i p q, p ≠ Sum.inl i → q ≠ Sum.inl i → u i p q = 0)
    (hdiag : ∀ i, u i (.inl i) (.inl i) = 0)
    (hQ : ∀ i, LinearIndependent ℂ (Q i))
    (hquot : ∀ i, (∑ j : {j : I // j ≠ i}, u i (.inl i) (.inl j.val) • Q i j) +
      (∑ q : B, u i (.inl i) (.inr q) • R i q) = 0)
    (hzero : ∀ p q, (∑ i, u i p q) = 0) :
    ∀ i, u i = 0 := by
  apply shared_arm_direct2258 u hsupport _ hzero
  intro i ho q
  have hQ0 : (∑ j : {j : I // j ≠ i}, u i (.inl i) (.inl j.val) • Q i j) = 0 := by
    simpa only [ho, zero_smul, Finset.sum_const_zero, add_zero] using hquot i
  have hcoeff := Fintype.linearIndependent_iff.mp (hQ i)
    (fun j => u i (.inl i) (.inl j.val)) hQ0
  rcases q with j|j
  · by_cases he : j = i
    · subst j
      exact hdiag i
    · exact hcoeff ⟨j,he⟩
  · exact ho j

#print axioms shared_arm_direct_of_quotient2258
end RectangularH3.SmallDeficit
