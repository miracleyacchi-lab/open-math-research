import HigherRawRetainedChartGuard1353
import HigherRetainedPrivateGauge1159
import Mathlib.Algebra.MvPolynomial.Monad

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial LinearMap

abbrev HigherScalarCell1600 (H I : Type*) (E : ℕ) :=
  ((I × H) ⊕ HigherCrossCell H) × Fin E

/-- Pull back the selected Schubert test on one fixed physical core.
Only the horizontal private basis is changed, by constants chosen at
the witness. Scalar private and crossed cells remain literal source
atoms, so they can be specialized by the actual t=0 slot prescription. -/
theorem higher_fixed_gauge_retained_pullback1600
    {H I J Core : Type} [Fintype J] [DecidableEq J] {E : ℕ}
    (T : HigherCellAtom H I J E → ℂ)
    (Q : MvPolynomial (HigherCellAtom H I J E) ℂ) (hQ : eval T Q ≠ 0)
    (P : H → Matrix (Fin E) J (MvPolynomial Core ℂ)) (c₀ : Core → ℂ)
    (hA : ∀ i, Function.Injective ((P i).map (eval c₀)).mulVec)
    (hT : ∀ i, Function.Injective
      (Matrix.of fun e j => T (.inl (i,j),e) : Matrix (Fin E) J ℂ).mulVec)
    (hR : ∀ i, LinearMap.range ((P i).map (eval c₀)).mulVecLin =
      LinearMap.range (Matrix.of fun e j => T (.inl (i,j),e) : Matrix (Fin E) J ℂ).mulVecLin) :
    ∃ (g : H → (J → ℂ) ≃ₗ[ℂ] (J → ℂ))
      (R : MvPolynomial (Core ⊕ HigherScalarCell1600 H I E) ℂ)
      (s₀ : HigherScalarCell1600 H I E → ℂ),
      eval (Sum.elim c₀ s₀) R ≠ 0 ∧
      (∀ (c : Core → ℂ) (s : HigherScalarCell1600 H I E → ℂ),
        eval (Sum.elim c s) R = eval
          (fun (q,e) => match q with
            | .inl (i,j) => ∑ t, eval c (P i e t) * g i (Pi.single j 1) t
            | .inr k => s (k,e)) Q) ∧
      (∀ k e, s₀ (k,e) = T (.inr k,e)) := by
  classical
  let X i := ((P i).map (eval c₀)).mulVecLin
  let Y i := (Matrix.of fun e j => T (.inl (i,j),e) : Matrix (Fin E) J ℂ).mulVecLin
  let g (i : H) := ((LinearEquiv.ofInjective (Y i) (hT i)).trans
    (LinearEquiv.ofEq _ _ (hR i).symm)).trans (LinearEquiv.ofInjective (X i) (hA i)).symm
  have hg (i : H) (x : J → ℂ) : X i (g i x) = Y i x := by
    unfold g
    simp only [LinearEquiv.trans_apply]
    exact congrArg Subtype.val ((LinearEquiv.ofInjective (X i) (hA i)).apply_symm_apply _)
  let f : HigherCellAtom H I J E → MvPolynomial (Core ⊕ HigherScalarCell1600 H I E) ℂ :=
    fun (q,e) => match q with
      | .inl (i,j) => ∑ t, rename Sum.inl (P i e t) * C (g i (Pi.single j 1) t)
      | .inr k => MvPolynomial.X (.inr (k,e))
  let R := bind₁ f Q
  let s₀ : HigherScalarCell1600 H I E → ℂ := fun (k,e) => T (.inr k,e)
  have hRead (c : Core → ℂ) (s : HigherScalarCell1600 H I E → ℂ) :
      eval (Sum.elim c s) R = eval
        (fun (q,e) => match q with
          | .inl (i,j) => ∑ t, eval c (P i e t) * g i (Pi.single j 1) t
          | .inr k => s (k,e)) Q := by
    change eval₂Hom (RingHom.id ℂ) (Sum.elim c s) (bind₁ f Q) = _
    rw [eval₂Hom_bind₁]
    change eval (fun q => eval (Sum.elim c s) (f q)) Q = _
    have he : (fun q => eval (Sum.elim c s) (f q)) =
        fun (q,e) => match q with
          | .inl (i,j) => ∑ t, eval c (P i e t) * g i (Pi.single j 1) t
          | .inr k => s (k,e) := by
      funext a
      rcases a with ⟨q,e⟩
      rcases q with (⟨i,j⟩|k)
      · simp [f,eval_rename,Function.comp_def]
      · simp [f]
    rw [he]
  refine ⟨g,R,s₀,?_ ,hRead,fun _ _ => rfl⟩
  rw [hRead]
  have hcon : (fun (q,e) => match q with
        | .inl (i,j) => ∑ t, eval c₀ (P i e t) * g i (Pi.single j 1) t
        | .inr k => s₀ (k,e)) = T := by
    funext a
    rcases a with ⟨q,e⟩
    rcases q with (⟨i,j⟩|k)
    · have he := congrFun (hg i (Pi.single j 1)) e
      simp only [X,Y,Matrix.mulVecLin_apply,Matrix.mulVec_single,MulOpposite.op_one,one_smul,
        Matrix.col_apply,Matrix.of_apply] at he
      change (∑ t, eval c₀ (P i e t) * g i (Pi.single j 1) t) = T (.inl (i,j),e) at he
      exact he
    · rfl
  rwa [hcon]

#print axioms higher_fixed_gauge_retained_pullback1600
end RectangularH3.LowDeficit
