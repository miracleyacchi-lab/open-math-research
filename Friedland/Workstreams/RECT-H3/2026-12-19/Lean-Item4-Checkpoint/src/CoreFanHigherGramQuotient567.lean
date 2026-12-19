import CoreFanHigherGramAlignment565
import CoreFanLowChartBudget313

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

/-- The trailing block of the inverse of a completion is a quotient by
its unaltered initial columns, not an independently chosen subspace. -/
theorem completed_record_quotient567 {J Q : Type} [Fintype J] [Fintype Q]
    [DecidableEq J] [DecidableEq Q]
    (A : Matrix (J ⊕ Q) (J ⊕ Q) ℂ) (hA : IsUnit A.det) :
    let M := (fanQuotientTail348 A⁻¹).mulVecLin
    Function.Surjective M ∧ ker M=range (A.submatrix _root_.id Sum.inl).mulVecLin := by
  classical
  dsimp only
  let M := (fanQuotientTail348 A⁻¹).mulVecLin
  let B := (A.submatrix _root_.id Sum.inl).mulVecLin
  have hM (u : J ⊕ Q → ℂ) : M u=(A⁻¹ *ᵥ u) ∘ Sum.inr := rfl
  have hB (v : J → ℂ) : A *ᵥ Sum.elim v (fun _ : Q => 0)=B v := by
    funext i
    simp [B,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  have hinv (u : J ⊕ Q → ℂ) : A *ᵥ (A⁻¹ *ᵥ u)=u := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hA,Matrix.one_mulVec]
  have hinv' (u : J ⊕ Q → ℂ) : A⁻¹ *ᵥ (A *ᵥ u)=u := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A hA,Matrix.one_mulVec]
  refine ⟨?_,?_⟩
  · intro w
    refine ⟨A *ᵥ Sum.elim 0 w,?_⟩
    rw [hM,hinv']
    rfl
  · change ker M=range B
    ext u
    rw [mem_ker]
    constructor
    · intro h
      refine ⟨(A⁻¹ *ᵥ u) ∘ Sum.inl,?_⟩
      rw [← hB,show Sum.elim ((A⁻¹ *ᵥ u) ∘ Sum.inl) (fun _ : Q => 0)=A⁻¹ *ᵥ u from ?_,hinv]
      funext i
      rcases i with i|i
      · rfl
      · exact (congrFun (hM u ▸ h) i).symm
    · rintro ⟨v,rfl⟩
      rw [← hB,hM,hinv']
      rfl

/-- The literal physical complement chart quotients by the precise raw
Gram radial span after the original mark coordinates are identified. -/
theorem higher_gram_actual_radial_quotient567 {a b c r E : ℕ} {U V : Type} {J : Type*}
    (e₁ : Fin a ≃ U) (e₂ : Fin b ≃ V) (e : Fin r ⊕ Fin E ≃ U × V)
    (t : HigherGramExtra565 J c r → ℂ)
    (z : HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) U V) (Fin r) (Fin E) → ℂ)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)).det)) :
    let x := higherGramExtension565 e₁ e₂ t z
    let R := rawRadialSpan313 (x ∘ Sum.inl)
    let β := e.trans (e₁.prodCongr e₂).symm
    let A := (higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)
    let C : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin E → ℂ) :=
      ⟨⟨fun u => u ∘ β,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    let M := (fanQuotientTail348 A⁻¹).mulVecLin.comp C
    Function.Surjective M ∧ ker M=R := by
  classical
  dsimp only
  let x := higherGramExtension565 e₁ e₂ t z
  let R := rawRadialSpan313 (x ∘ Sum.inl)
  let β := e.trans (e₁.prodCongr e₂).symm
  let A := (higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)
  let C : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin E → ℂ) :=
    ⟨⟨fun u => u ∘ β,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let M := (fanQuotientTail348 A⁻¹).mulVecLin
  obtain ⟨hs,hk⟩ := completed_record_quotient567 A hA
  have hC : Function.Surjective C := by
    intro y
    exact ⟨y ∘ β.symm,funext fun i => congrArg y (β.symm_apply_apply i)⟩
  have hCi : Function.Injective C := by
    intro v w h
    funext i
    have hh := congrFun h (β.symm i)
    change v (β (β.symm i))=w (β (β.symm i)) at hh
    rwa [β.apply_symm_apply] at hh
  have hRad (i : Fin r) : (A.submatrix _root_.id Sum.inl).col i =
      C (literalRadial302 (x ∘ Sum.inl) i) := by
    funext j
    change A j (.inl i) = literalRadial302 (x ∘ Sum.inl) i (β j)
    have hEq := higher_gram_extension_exact565 e₁ e₂ t z
    change A j (.inl i) = ((literalMarkOf294 (x ∘ Sum.inl)).x i (β j).1) *
      ((literalMarkOf294 (x ∘ Sum.inl)).y i (β j).2)
    rw [hEq.1 i (β j).1,hEq.2.1 i (β j).2]
    simp [A,higherAmbientPoly412,fanQuotientBasis348,higherLiteralProductPoly416,
      Matrix.map_apply,β]
  have hR : R.map C=range (A.submatrix _root_.id Sum.inl).mulVecLin := by
    rw [show R=Submodule.span ℂ (Set.range (literalRadial302 (x ∘ Sum.inl))) from rfl,
      Submodule.map_span,Matrix.range_mulVecLin]
    congr 1
    ext v
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,hRad i⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,(hRad i).symm⟩
  change Function.Surjective (M.comp C) ∧ ker (M.comp C)=R
  refine ⟨hs.comp hC,?_⟩
  rw [LinearMap.ker_comp,hk,← hR,Submodule.comap_map_eq,LinearMap.ker_eq_bot.mpr hCi,sup_bot_eq]

#print axioms completed_record_quotient567
#print axioms higher_gram_actual_radial_quotient567
end
end RectangularH3.FortyEight.SmallWide
