import CyclicFillPhysical0005

namespace RectangularH3.G29OneTarget
open Matrix LinearMap
open scoped TensorProduct

theorem fill_contains_quotient_ker0005 {I J : Type*} [Fintype I] [Fintype J] {b c : Nat}
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (y : I → Fin b → ℂ) (z : J → Fin c → ℂ)
    (P : (Fin b → ℂ) →ₗ[ℂ] U) (Q : (Fin c → ℂ) →ₗ[ℂ] W)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q)
    (hy : P.ker ≤ Submodule.span ℂ (Set.range y)) (hz : Q.ker ≤ Submodule.span ℂ (Set.range z)) :
    ((TensorProduct.map P Q).comp (physicalPairCoordinates2320 b c).symm.toLinearMap).ker ≤
      LinearMap.range (cyclicFill0005 y z).mulVecLin := by
  let e := physicalPairCoordinates2320 b c
  let S := LinearMap.range (cyclicFill0005 y z).mulVecLin
  intro v hv
  have h0 : e.symm v ∈ (TensorProduct.map P Q).ker := hv
  have hk := tensor_head_contains_exact_ker2320 P Q hP hQ (S.comap e.toLinearMap)
    (fun a ha w => by
      have hl : Submodule.span ℂ (Set.range y) ≤
          S.comap (e.toLinearMap.comp ((TensorProduct.mk ℂ _ _).flip w)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact fill_own_y_mem0005 y z j w
      exact hl (hy ha))
    (fun a ha w => by
      have hl : Submodule.span ℂ (Set.range z) ≤
          S.comap (e.toLinearMap.comp (TensorProduct.mk ℂ _ _ w)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact fill_own_z_mem0005 y z w j
      exact hl (hz ha))
  have hmem := hk h0
  change e (e.symm v) ∈ S at hmem
  rwa [LinearEquiv.apply_symm_apply] at hmem

theorem filled_matrix_surjective0005 {I J L Z : Type*}
    [Fintype J] [Fintype L] [AddCommGroup Z] [Module ℂ Z]
    (H : Matrix I J ℂ) (T : Matrix I L ℂ) (Q : (I → ℂ) →ₗ[ℂ] Z)
    (hH : Q.ker ≤ H.mulVecLin.range) (hT : Function.Surjective (Q.comp T.mulVecLin)) :
    Function.Surjective (Matrix.fromCols H T).mulVec := by
  let F := (Matrix.fromCols H T).mulVecLin
  have hleft : H.mulVecLin.range ≤ F.range := by
    rintro x ⟨u,rfl⟩
    refine ⟨Sum.elim u 0,?_⟩
    change (Matrix.fromCols H T).mulVec (Sum.elim u 0) = H.mulVec u
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]
  apply surjective_of_projected_and_kernel F Q _ (fun _ hx => hleft (hH hx))
  intro q
  obtain ⟨u,hu⟩ := hT q
  refine ⟨Sum.elim 0 u,?_⟩
  change Q ((Matrix.fromCols H T).mulVec (Sum.elim 0 u)) = q
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add]
  exact hu

#print axioms fill_contains_quotient_ker0005
#print axioms filled_matrix_surjective0005
end RectangularH3.G29OneTarget
