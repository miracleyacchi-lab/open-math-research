import OddParam
namespace RectangularH3.ShortJoint
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {b : ℕ} {V A O : Type} [Fintype A] [Fintype O]
def projM (x : O → A → MvPolynomial V ℂ) (y : O → Fin b → MvPolynomial V ℂ) :
    Matrix (Fin b × A) (O × Bool) (MvPolynomial V ℂ) :=
  fun (j,i) (t,e) => C (if e then 1 else -slope j) * (y t j * x t i)
omit [Fintype A] in
theorem projM_act (x : O → A → MvPolynomial V ℂ) (y : O → Fin b → MvPolynomial V ℂ)
    (p : V → ℂ) (f : O × Bool → ℂ) (j : Fin b) (i : A) :
    ((projM x y).map (eval p)).mulVec f (j,i) =
      ∑ t, (f (t,true) - slope j * f (t,false)) * (ev p y t j * ev p x t i) := by
  classical
  change (∑ t : O × Bool, eval p (projM x y (j,i) t) * f t) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_bool]
  simp [projM,ev]
  ring
omit [Fintype A] in
theorem projM_iff (x : O → A → MvPolynomial V ℂ) (y : O → Fin b → MvPolynomial V ℂ)
    (p : V → ℂ) :
    (∀ F : Fin b → A → ℂ, ∃ f : O → Bool → ℂ, ∀ j i,
      (∑ t, (f t true - slope j * f t false) * (ev p y t j * ev p x t i)) = F j i) ↔
    Function.Surjective ((projM x y).map (eval p)).mulVec := by
  constructor
  · intro h T
    obtain ⟨f,hf⟩ := h (fun j i => T (j,i))
    refine ⟨fun (t,e) => f t e,?_⟩
    funext ⟨j,i⟩
    rw [projM_act]
    exact hf j i
  · intro h F
    obtain ⟨f,hf⟩ := h (fun (j,i) => F j i)
    refine ⟨fun t e => f (t,e),?_⟩
    intro j i
    rw [← projM_act]
    exact congrFun hf (j,i)

theorem old_joint {D : Type} [Fintype D]
    (x : O → A → MvPolynomial V ℂ) (y : O → Fin b → MvPolynomial V ℂ)
    (z : O → D → MvPolynomial V ℂ)
    (hc : ∃ p, LocalSpan (N := Empty) (ev p x) (swapLabels (fun t : Empty ⊕ O => ev p y (Sum.elim Empty.elim id t)))
      (swapLabels (fun t : Empty ⊕ O => ev p z (Sum.elim Empty.elim id t))))
    (hd : ∃ p, Function.Surjective ((projM x y).map (eval p)).mulVec) :
    ∃ p, LocalSpan (N := Empty) (ev p x) (swapLabels (fun t : Empty ⊕ O => ev p y (Sum.elim Empty.elim id t)))
      (swapLabels (fun t : Empty ⊕ O => ev p z (Sum.elim Empty.elim id t))) ∧
      Function.Surjective ((projM x y).map (eval p)).mulVec := by
  let yo : O ⊕ Empty → Fin b → MvPolynomial V ℂ := Sum.elim y Empty.elim
  let zo : O ⊕ Empty → D → MvPolynomial V ℂ := Sum.elim z Empty.elim
  have ey (p : V → ℂ) : ev p yo =
      swapLabels (fun t : Empty ⊕ O => ev p y (Sum.elim Empty.elim id t)) := by
    funext t j
    cases t with
    | inl => rfl
    | inr t => exact Empty.elim t
  have ez (p : V → ℂ) : ev p zo =
      swapLabels (fun t : Empty ⊕ O => ev p z (Sum.elim Empty.elim id t)) := by
    funext t j
    cases t with
    | inl => rfl
    | inr t => exact Empty.elim t
  let I : Bool → Type | false => A × Fin b × D | true => Fin b × A
  let J : Bool → Type | false => LC A (Fin b) D O Empty | true => O × Bool
  let (s : Bool) : Fintype (I s) := match s with
    | false => inferInstanceAs (Fintype (A × Fin b × D))
    | true => inferInstanceAs (Fintype (Fin b × A))
  let (s : Bool) : Fintype (J s) := match s with
    | false => inferInstanceAs (Fintype (LC A (Fin b) D O Empty))
    | true => inferInstanceAs (Fintype (O × Bool))
  let M (s : Bool) : Matrix (I s) (J s) (MvPolynomial V ℂ) := match s with
    | false => lm x yo zo
    | true => projM x y
  have hh (s : Bool) : ∃ p, Function.Surjective ((M s).map (eval p)).mulVec := by
    cases s
    · obtain ⟨p,h⟩ := hc
      refine ⟨p,(lm_iff x yo zo p).mp ?_⟩
      rwa [ey,ez]
    · exact hd
  obtain ⟨p,hp⟩ := simultaneous_dep M hh
  refine ⟨p,?_,hp true⟩
  rw [← ey,← ez]
  exact (lm_iff x yo zo p).mpr (hp false)
#print axioms projM_iff
end
end RectangularH3.ShortJoint
