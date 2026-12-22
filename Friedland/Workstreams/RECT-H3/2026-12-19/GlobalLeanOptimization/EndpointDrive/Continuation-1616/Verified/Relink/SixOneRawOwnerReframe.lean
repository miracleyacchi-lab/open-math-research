import SixOneRawOwnerThreeRestrictions
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function
noncomputable section

theorem rawOwner_reframe_same_quotient {B I L : Type*}
    [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L]
    (E : I ⊕ L ≃ B) (Q : (B → ℂ) →ₗ[ℂ] (I → ℂ))
    (hQ : Surjective Q) (Y : Basis L ℂ (LinearMap.ker Q)) :
    ∃ F : Matrix B B ℂ, F.det ≠ 0 ∧
      (((F⁻¹ : Matrix B B ℂ).submatrix (fun i => E (Sum.inl i)) id).mulVecLin = Q) ∧
      ∀ j, F.col (E (Sum.inr j)) = (Y j).val := by
  classical
  obtain ⟨A,hA,hY⟩ := SixOneCommonOwnerChart.ownerFrame_of_basis Q hQ Y
  let S : (B → ℂ) ≃ₗ[ℂ] ((I → ℂ) × (L → ℂ)) :=
    { toFun := fun x => (fun i => x (E (Sum.inl i)), fun l => x (E (Sum.inr l)))
      invFun := fun x b => (E.symm b).elim x.1 x.2
      left_inv := by
        intro x
        funext b
        obtain ⟨j,rfl⟩ := E.surjective b
        cases j <;> simp
      right_inv := by
        intro x
        apply Prod.ext <;> funext j <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let H := S.trans A
  let F := H.toLinearMap.toMatrix'
  let G := H.symm.toLinearMap.toMatrix'
  have hGF : G * F = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have he : H.symm.toLinearMap.comp H.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [he,LinearMap.toMatrix'_id]
  have hf : F.det ≠ 0 := by
    intro hz
    have hv := congrArg Matrix.det hGF
    rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hv
    exact zero_ne_one hv
  refine ⟨F,hf,?_,?_⟩
  · rw [Matrix.inv_eq_left_inv hGF]
    apply LinearMap.ext
    intro x
    funext i
    change G.mulVec x (E (Sum.inl i)) = Q x i
    rw [LinearMap.toMatrix'_mulVec]
    have h := congrFun (hA (S (H.symm x)).1 (S (H.symm x)).2) i
    change Q (H (H.symm x)) i = H.symm x (E (Sum.inl i)) at h
    rw [H.apply_symm_apply] at h
    exact h.symm
  · intro j
    have h : S (Pi.single (E (Sum.inr j)) (1:ℂ)) = (0,Pi.single j 1) := by
      apply Prod.ext <;> funext l
      · change (Pi.single (E (Sum.inr j)) (1:ℂ) : B → ℂ) (E (Sum.inl l)) = _
        simp [E.injective.eq_iff]
      · change (Pi.single (E (Sum.inr j)) (1:ℂ) : B → ℂ) (E (Sum.inr l)) = _
        simp [Pi.single_apply,E.injective.eq_iff]
    rw [← Matrix.mulVec_single_one,LinearMap.toMatrix'_mulVec]
    change A (S _) = _
    rw [h,hY]
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.rawOwner_reframe_same_quotient
