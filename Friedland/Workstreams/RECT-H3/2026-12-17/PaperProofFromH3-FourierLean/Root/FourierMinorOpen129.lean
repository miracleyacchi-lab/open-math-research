import FourierAugmented129
import ContactColumns

/-! Turn one literal augmented-column witness into a principal open on
unrestricted marks. This is not the producer of that witness. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section
variable {r a b c : ℕ}

abbrev AugRows (a b c : ℕ) := Fin c × Fin b × Fin a

def augPolynomial (j0 : Fin r → Fin b) :
    Matrix (AugRows a b c) (AugIndex (c := c) j0) (MvPolynomial (Marks r a b c) ℂ)
  | (k,j,i), .inl (l,t) =>
      if k = l then X (.inl (t, .inr j)) * X (.inl (t,.inl i)) else 0
  | (k,j,i), .inr ⟨t,s⟩ =>
      if j = s.val then X (.inr (t,k)) * X (.inl (t,.inl i)) else 0

theorem augPolynomial_eval (z : Marks r a b c → ℂ) (j0 : Fin r → Fin b)
    (k : Fin c) (j : Fin b) (i : Fin a) (col : AugIndex (c:=c) j0) :
    ((augPolynomial j0).map (eval z)) (k,j,i) col =
      augmentedColumn z j0 col k j i := by
  classical
  rcases col with ⟨l,t⟩ | ⟨t,s⟩
  · by_cases h : k = l
    · subst l
      simp [augPolynomial, augmentedColumn, radial, xAt, yAt]
    · simp [augPolynomial, augmentedColumn, h]
  · by_cases h : j = s.val
    · subst j
      simp [augPolynomial, augmentedColumn, basisSecond, pureSecondMap, xAt]
    · simp [augPolynomial, augmentedColumn, basisSecond, pureSecondMap, Pi.single_apply, h]

theorem augPolynomial_mulVec (z : Marks r a b c → ℂ) (j0 : Fin r → Fin b)
    (d : AugIndex (c:=c) j0 → ℂ) (k : Fin c) (j : Fin b) (i : Fin a) :
    ((augPolynomial j0).map (eval z)).mulVec d (k,j,i) =
      (∑ l, d l • augmentedColumn z j0 l) k j i := by
  classical
  unfold Matrix.mulVec dotProduct
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [augPolynomial_eval, mul_comm]

theorem augmented_columns_iff (z : Marks r a b c → ℂ) (j0 : Fin r → Fin b) :
    LinearIndependent ℂ (augmentedColumn z j0) ↔
      Function.Injective ((augPolynomial j0).map (eval z)).mulVec := by
  classical
  let A : Matrix (AugRows a b c) (AugIndex (c:=c) j0) ℂ :=
    (augPolynomial j0).map (eval z)
  change LinearIndependent ℂ (augmentedColumn z j0) ↔ Function.Injective A.mulVecLin
  rw [Fintype.linearIndependent_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h d hd
    have hz : ∑ l, d l • augmentedColumn z j0 l = 0 := by
      funext k j i
      rw [← augPolynomial_mulVec z j0 d]
      exact congrFun hd (k,j,i)
    funext l
    exact h d hz l
  · intro h d hd
    have hz : A.mulVecLin d = 0 := by
      funext row
      rcases row with ⟨k,j,i⟩
      change A.mulVec d (k,j,i) = 0
      rw [augPolynomial_mulVec, hd]
      rfl
    intro l
    exact congrFun (h d hz) l

theorem generic_of_one_augmented_witness (j0 : Fin r → Fin b)
    (h : ∃ z : Marks r a b c → ℂ, LinearIndependent ℂ (augmentedColumn z j0)) :
    Contact.Generic (fun z : Marks r a b c → ℂ => Function.Injective (codedSecond z)) := by
  classical
  have hm : Contact.Generic (fun z : Marks r a b c → ℂ =>
      Function.Injective ((augPolynomial j0).map (eval z)).mulVec) := by
    apply Contact.generic_injective
    obtain ⟨z,hz⟩ := h
    exact ⟨z, (augmented_columns_iff z j0).mp hz⟩
  have hp : Contact.Generic (fun z : Marks r a b c → ℂ => ∀ t, yAt z t (j0 t) ≠ 0) := by
    apply Contact.generic_forall
    intro t
    refine ⟨X (.inl (t,.inr (j0 t))), X_ne_zero _, ?_⟩
    intro z hz
    simpa [yAt] using hz
  exact (hp.and hm).mono fun z hz =>
    codedSecond_injective_of_augmented z j0 hz.1 ((augmented_columns_iff z j0).mpr hz.2)

#print axioms augPolynomial_eval
#print axioms augmented_columns_iff
#print axioms generic_of_one_augmented_witness
end
end RectangularH3.FortyEight.Mixed
