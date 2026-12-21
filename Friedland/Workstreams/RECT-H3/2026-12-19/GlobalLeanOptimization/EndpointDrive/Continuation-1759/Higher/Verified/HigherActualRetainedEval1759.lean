import HigherOriginalCoreFromRetained1732
import HigherRetainedFullOwnerGuard1445

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial

/-- Use the same retained polynomial point for the original three-owner
construction: pair and triple matrix tests become precisely its linear tests. -/
theorem higher_actual_retained_eval1759
    {I D : Type} {B E n : ℕ}
    (e : Fin E ≃ Fin B ⊕ (Fin B ⊕ D)) (d : D ↪ Fin B)
    (Q : MvPolynomial (HigherCellAtom (HigherMarkedOwners1732 n) I (Fin B) E) ℂ)
    (hQ : Q ≠ 0) :
    ∃ T : HigherCellAtom (HigherMarkedOwners1732 n) I (Fin B) E → ℂ,
      eval T Q ≠ 0 ∧
      let U := Fin B → ℂ
      let H := HigherMarkedOwners1732 n
      let Mx (i : H) := (Matrix.of fun r j => T (.inl (i,j),r) : Matrix (Fin E) (Fin B) ℂ)
      let M (i : H) := (Mx i).mulVecLin
      let L := M (.inl (.inl false))
      let R := M (.inl (.inl true))
      let Fs : Unit ⊕ Fin n → U →ₗ[ℂ] (Fin E → ℂ) :=
        Sum.elim (fun _ => M (.inl (.inr ()))) (fun j => M (.inr j))
      (∀ i : H, Function.Injective (M i)) ∧
      Function.Injective (fun x : U × U => L x.1 + R x.2) ∧
      Function.Injective (fun x : U × U => L x.1 + Fs (.inl ()) x.2) ∧
      Function.Injective (fun x : U × U => R x.1 + Fs (.inl ()) x.2) ∧
      ∀ i, Function.Surjective (fun x : U × U × U => L x.1 + R x.2.1 + Fs i x.2.2) := by
  classical
  let H := HigherMarkedOwners1732 n
  let l : H := .inl (.inl false)
  let r : H := .inl (.inl true)
  let f : H := .inl (.inr ())
  obtain ⟨T,hT,hI,hLR,hLF,hRF,hFull⟩ :=
    higher_retained_full_owner_guard1445 l r f (fun h => Bool.false_ne_true (Sum.inl.inj (Sum.inl.inj h)))
      (fun h => Sum.inr_ne_inl (Sum.inl.inj h))
      (fun h => Sum.inr_ne_inl (Sum.inl.inj h)) e d Q hQ
  let U := Fin B → ℂ
  let Mx (i : H) : Matrix (Fin E) (Fin B) ℂ :=
    Matrix.of fun a b => T (Sum.inl (i,b),a)
  let M (i : H) := (Mx i).mulVecLin
  have hOne (i : H) :
      (higherHorizontalBlock1353 (I:=I) i).map (eval T) = Mx i := by
    ext a b
    exact MvPolynomial.eval_X _
  have hPair (i j : H) (x y : U) :
      ((higherHorizontalPair1353 (I:=I) i j).map (eval T)).mulVec
        (Sum.elim x y) = M i x + M j y := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
      higherHorizontalPair1353, Sum.elim_inl, Sum.elim_inr, M, Matrix.mulVecLin_apply,
      Pi.add_apply, Mx, Matrix.of_apply, higherHorizontalBlock1353, MvPolynomial.eval_X]
  have hTriple (i : H) (x : (Fin B ⊕ Fin B) ⊕ Fin B → ℂ) :
      ((higherHorizontalTriple1353 (I:=I) l r i).map (eval T)).mulVec x =
        M l (x ∘ Sum.inl ∘ Sum.inl) + M r (x ∘ Sum.inl ∘ Sum.inr) + M i (x ∘ Sum.inr) := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
      higherHorizontalTriple1353, higherHorizontalPair1353, Sum.elim_inl, Sum.elim_inr,
      M, Matrix.mulVecLin_apply, Pi.add_apply, Mx, Matrix.of_apply, Function.comp_apply,
      higherHorizontalBlock1353, MvPolynomial.eval_X]
  have hPairI (i j : H) (h : Function.Injective
      ((higherHorizontalPair1353 (I:=I) i j).map (eval T)).mulVec) :
      Function.Injective (fun x : U × U => M i x.1 + M j x.2) := by
    intro x y hxy
    have hh := h ((hPair i j x.1 x.2).trans (hxy.trans (hPair i j y.1 y.2).symm))
    exact Prod.ext (funext fun a => congrFun hh (.inl a)) (funext fun a => congrFun hh (.inr a))
  refine ⟨T,hT,fun i => ?_,hPairI l r hLR,hPairI l f hLF,hPairI r f hRF,?_⟩
  · have hu := hI i
    rw [hOne i] at hu
    exact hu
  · let w : Unit ⊕ Fin n → H := Sum.elim (fun _ => f) Sum.inr
    have hw (i : Unit ⊕ Fin n) : w i ≠ l ∧ w i ≠ r := by
      cases i with
      | inl => exact ⟨fun h => Sum.inr_ne_inl (Sum.inl.inj h),
          fun h => Sum.inr_ne_inl (Sum.inl.inj h)⟩
      | inr => exact ⟨fun h => Sum.inr_ne_inl h,fun h => Sum.inr_ne_inl h⟩
    intro i y
    obtain ⟨x,hx⟩ := hFull ⟨w i,hw i⟩ y
    refine ⟨(x ∘ Sum.inl ∘ Sum.inl,x ∘ Sum.inl ∘ Sum.inr,x ∘ Sum.inr),?_⟩
    have hx' := (hTriple (w i) x).symm.trans hx
    cases i <;> exact hx'

#print axioms higher_actual_retained_eval1759
end RectangularH3.LowDeficit
