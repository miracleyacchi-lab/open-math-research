import ContactOpen
import Mathlib.Algebra.MvPolynomial.Rename

/-! A simultaneous chart over base and auxiliary variables can be
restricted to a constant auxiliary slice if the field is infinite. -/
namespace RectangularH3.FortyEight
open MvPolynomial
noncomputable section
variable {K σ τ : Type*} [Field K]

theorem freeze_aux [Infinite K] {P : (σ ⊕ τ → K) → Prop}
    (h : Contact.Generic P) :
    ∃ y : τ → K, Contact.Generic (fun x : σ → K => P (Sum.elim x y)) := by
  obtain ⟨f,hf,hp⟩ := h
  obtain ⟨z,hz⟩ := (show Contact.Generic (fun x => eval x f ≠ 0) from
    ⟨f,hf,fun _ h => h⟩).nonempty
  let y : τ → K := z ∘ Sum.inr
  let sub : MvPolynomial (σ ⊕ τ) K →+* MvPolynomial σ K :=
    eval₂Hom C (Sum.elim X (fun j => C (y j)))
  have he (x : σ → K) : eval x (sub f) = eval (Sum.elim x y) f := by
    have H : (eval x).comp sub = eval (Sum.elim x y) := by
      apply MvPolynomial.ringHom_ext
      · intro k
        simp [sub]
      · intro i
        cases i <;> simp [sub]
    exact DFunLike.congr_fun H f
  refine ⟨y,sub f,?_,?_⟩
  · intro hzero
    have eq : Sum.elim (z ∘ Sum.inl) y = z := by
      funext u
      cases u <;> rfl
    apply hz
    have H := he (z ∘ Sum.inl)
    rw [eq,hzero,map_zero] at H
    exact H.symm
  · intro x hx
    rw [he] at hx
    exact hp _ hx

#print axioms freeze_aux
end
end RectangularH3.FortyEight
