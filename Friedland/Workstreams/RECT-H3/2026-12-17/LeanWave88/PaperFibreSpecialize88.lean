import PaperDominance57

/-! Specialize one side of a two-part polynomial record without identifying
any coordinates of the other side. -/
namespace RectangularH3.Paper
open MvPolynomial
variable {K A B : Type*} [Field K]

def PolynomialDense88 {I : Type*} (S : Set (I → K)) : Prop :=
  ∀ p : MvPolynomial I K, p ≠ 0 → ∃ x ∈ S, eval x p ≠ 0

noncomputable def specRight88 (p : MvPolynomial (A ⊕ B) K) (y : B → K) :
    MvPolynomial A K := bind₁ (Sum.elim X (C ∘ y)) p

noncomputable def specLeft88 (p : MvPolynomial (A ⊕ B) K) (x : A → K) :
    MvPolynomial B K := bind₁ (Sum.elim (C ∘ x) X) p

theorem eval_specRight88 (p : MvPolynomial (A ⊕ B) K) (x : A → K) (y : B → K) :
    eval x (specRight88 p y) = eval (Sum.elim x y) p := by
  change eval₂Hom (RingHom.id K) x (bind₁ (Sum.elim X (C ∘ y)) p) = _
  rw [eval₂Hom_bind₁]
  have h : (fun i => eval₂Hom (RingHom.id K) x (Sum.elim X (C ∘ y) i)) = Sum.elim x y := by
    funext i
    cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,eval₂Hom_X',
      eval₂Hom_C,RingHom.id_apply]
  rw [h]
  rfl

theorem eval_specLeft88 (p : MvPolynomial (A ⊕ B) K) (x : A → K) (y : B → K) :
    eval y (specLeft88 p x) = eval (Sum.elim x y) p := by
  change eval₂Hom (RingHom.id K) y (bind₁ (Sum.elim (C ∘ x) X) p) = _
  rw [eval₂Hom_bind₁]
  have h : (fun i => eval₂Hom (RingHom.id K) y (Sum.elim (C ∘ x) X i)) = Sum.elim x y := by
    funext i
    cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,eval₂Hom_X',
      eval₂Hom_C,RingHom.id_apply]
  rw [h]
  rfl

#print axioms eval_specRight88
#print axioms eval_specLeft88
end RectangularH3.Paper
