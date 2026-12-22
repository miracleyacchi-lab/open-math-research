import SharedSpineShiftBlockTensorReadback
import SharedSpineFirstBatchVandermonde

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
variable {K D V : Type} [Field K] [Fintype D] [DecidableEq D]
  [AddCommGroup V] [Module K V]

noncomputable def shiftBlockFixedFirstRows (n : D → ℕ)
    (e : V ≃ₗ[K] BatchCoreInput K n) (ξ η : ∀ g, Fin (n g+1) → K) (i : Bool) :
    V →ₗ[K] V × (D → K) :=
  (e.symm.prodCongr (LinearEquiv.refl K (D → K))).toLinearMap.comp
    ((shiftBlockBatchRows n ξ η i).comp e.toLinearMap)

theorem shiftBlock_fixed_first_rows_factored
    (n : D → ℕ) (e : V ≃ₗ[K] BatchCoreInput K n)
    (ξ η : ∀ g, Fin (n g+1) → K)
    (hξ : ∀ g (j : Fin (n g)), ξ g j.succ ≠ ξ g j.castSucc)
    (hη : ∀ g (j : Fin (n g)), η g j.castSucc ≠ η g j.succ) :
    let F := shiftBlockFixedFirstRows n e ξ η
    let Q := scalarTangentPreRaw (LinearMap.inl K _ _) F
    let v := fun t => shiftBlockFirstFactor n ξ η t ⊗ₜ[K] e.symm (shiftBlockSecondFactor n ξ η t)
    LinearIndependent K v ∧ Submodule.span K (Set.range v) = Q.ker ∧ Function.Surjective Q := by
  classical
  dsimp only
  let E := TensorProduct.congr (LinearEquiv.refl K (Option Bool → K)) e
  let W := e.symm.prodCongr (LinearEquiv.refl K (D → K))
  let P := scalarTangentPreRaw (LinearMap.inl K _ _) (shiftBlockBatchRows n ξ η)
  let Q := scalarTangentPreRaw (LinearMap.inl K _ _) (shiftBlockFixedFirstRows n e ξ η)
  have hQ (z) : Q z = W (P (E z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add,hz,hz']
    | tmul x y =>
      change _ = W (P (x ⊗ₜ[K] e y))
      simp only [Q,P,scalar_physical_row_sum,scalar_physical_rows_tmul,map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro i _
      cases i with
      | none => simp [W]
      | some i => simp [W,shiftBlockFixedFirstRows]
  have hker : P.ker.map E.symm.toLinearMap = Q.ker := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      change P u = 0 at hu
      change Q (E.symm u) = 0
      rw [hQ,E.apply_symm_apply,hu,map_zero]
    · intro hz
      refine ⟨E z,?_,E.symm_apply_apply z⟩
      change Q z = 0 at hz
      rw [hQ] at hz
      exact W.injective (by simpa only [map_zero] using hz)
  obtain ⟨hi,hk,hs⟩ := shiftBlock_scalar_batch_factored_kernel n ξ η hξ hη
  let v := fun t => shiftBlockFirstFactor n ξ η t ⊗ₜ[K] shiftBlockSecondFactor n ξ η t
  have hv : (fun t => shiftBlockFirstFactor n ξ η t ⊗ₜ[K] e.symm (shiftBlockSecondFactor n ξ η t)) =
      E.symm.toLinearMap ∘ v := by
    funext t
    simp [E,v,TensorProduct.congr_symm]
  change LinearIndependent K _ ∧ Submodule.span K (Set.range _) = Q.ker ∧ Function.Surjective Q
  rw [hv]
  refine ⟨hi.map' E.symm.toLinearMap E.symm.ker,?_,?_⟩
  · rw [Set.range_comp,←Submodule.map_span,hk,hker]
  · intro u
    obtain ⟨z,hz⟩ := hs (W.symm u)
    refine ⟨E.symm z,?_⟩
    rw [hQ,E.apply_symm_apply,show P z = W.symm u from hz,W.apply_symm_apply]

omit [Fintype D] [DecidableEq D] in
theorem shiftBlock_fixed_first_P_onto (n : D → ℕ) (e : V ≃ₗ[K] BatchCoreInput K n)
    (ξ η : ∀ g, Fin (n g+1) → K) :
    Function.Surjective ((LinearMap.snd K V (D → K)).comp (shiftBlockFixedFirstRows n e ξ η false)) := by
  classical
  intro u
  refine ⟨e.symm (fun g => Pi.single (Fin.last (n g)) (u g)),?_⟩
  simp only [shiftBlockFixedFirstRows,shiftBlockBatchRows,Bool.false_eq_true,if_false,
    LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,
    LinearEquiv.prodCongr_apply,LinearEquiv.refl_apply,LinearMap.snd_apply]
  funext g
  change (blockFp (n g) (Pi.single (Fin.last (n g)) (u g))) (Fin.last (n g+1)) = u g
  simp [blockFp,Fintype.linearCombination_apply_single]

#print axioms shiftBlock_fixed_first_rows_factored
#print axioms shiftBlock_fixed_first_P_onto
noncomputable def fixedFirstLiteralFrame (n : D → ℕ)
    (e : V ≃ₗ[K] BatchCoreInput K n) (lam : K) (g : D) :
    Dual K (V × (D → K)) :=
  (batchLiteralCovector n lam g).comp
    (((e.prodCongr (LinearEquiv.refl K (D → K))).trans (batchCoreSplit n).symm).toLinearMap)

theorem shiftBlock_fixed_first_pencil_entire (n : D → ℕ) (e : V ≃ₗ[K] BatchCoreInput K n)
    (ξ η : ∀ g, Fin (n g+1) → K) (lam : K) (φ : Dual K (V × (D → K))) :
    φ ∈ Submodule.span K (Set.range (fixedFirstLiteralFrame n e lam)) ↔
    ∀ y, φ (shiftBlockFixedFirstRows n e ξ η false y - lam • LinearMap.inl K _ _ y) = 0 := by
  classical
  let E := (e.prodCongr (LinearEquiv.refl K (D → K))).trans (batchCoreSplit n).symm
  let E' := E.dualMap
  have hp (y : V) : E (shiftBlockFixedFirstRows n e ξ η false y - lam • LinearMap.inl K _ _ y) =
      batchCoreFp n (e y) - lam • batchCoreF0 n (e y) := by
    rw [map_sub,map_smul]
    congr 1
    · simp [E,shiftBlockFixedFirstRows,shiftBlockBatchRows]
    · change lam • ((batchCoreSplit n).symm (e y,0)) = _
      rw [← batchCoreSplit_F0 n (e y),LinearEquiv.symm_apply_apply]
  have hm : Submodule.span K (Set.range (fixedFirstLiteralFrame n e lam)) =
      (Submodule.span K (Set.range (batchLiteralCovector n lam))).map E'.toLinearMap := by
    rw [Submodule.map_span,←Set.range_comp]
    rfl
  rw [hm]
  constructor
  · rintro ⟨ψ,hψ,rfl⟩ y
    change ψ (E (shiftBlockFixedFirstRows n e ξ η false y - lam • LinearMap.inl K _ _ y)) = 0
    rw [hp]
    exact (batch_first_pencil_annihilator_exact n lam ψ).mpr hψ (e y)
  · intro h
    refine ⟨E'.symm φ,?_,E'.apply_symm_apply φ⟩
    apply (batch_first_pencil_annihilator_exact n lam (E'.symm φ)).mp
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [←hp]
    exact (DFunLike.congr_fun (E'.apply_symm_apply φ) _).trans (h z)

#print axioms shiftBlock_fixed_first_pencil_entire
end RectangularH3.SharedSpine
