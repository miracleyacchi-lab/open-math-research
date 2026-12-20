import SharedSpineShiftBlockwise
import SharedSpinePhysicalScalarCore
import SharedSpineFixedPActualShiftReference

namespace RectangularH3.SharedSpine
open LinearMap TensorProduct
variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]
noncomputable def shiftBlockTensorRows (n : D → ℕ) :
    ((Option Bool → K) ⊗[K] BatchCoreInput K n) ≃ₗ[K]
      ((g : D) → ShiftBlockRaw K (n g)) :=
  scalarPhysicalRows.trans
    { toFun := fun u g => (u none g, u (some false) g, u (some true) g)
      invFun := fun u i g => match i with
        | none => (u g).1
        | some false => (u g).2.1
        | some true => (u g).2.2
      left_inv := by intro u; funext i g; rcases i with _ | (_|_) <;> rfl
      right_inv := by intro u; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

noncomputable def shiftBlockBatchRows (n : D → ℕ) (ξ η : ∀ g, Fin (n g+1) → K)
    (i : Bool) : BatchCoreInput K n →ₗ[K] BatchCoreInput K n × (D → K) :=
  if i then (batchCoreSplit n).toLinearMap.comp
    (LinearMap.pi fun g => (((blockF0 (n g)).comp (blockWeight (ξ g))) +
      ((blockFp (n g)).comp (blockWeight (η g)))).comp (LinearMap.proj g))
  else (batchCoreSplit n).toLinearMap.comp (batchCoreFp n)

omit [Fintype D] [DecidableEq D] in
theorem shiftBlock_raw_batch_commutes (n : D → ℕ) (ξ η : ∀ g, Fin (n g+1) → K)
    (z : (Option Bool → K) ⊗[K] BatchCoreInput K n) :
    scalarTangentPreRaw (LinearMap.inl K _ _) (shiftBlockBatchRows n ξ η) z =
      batchCoreSplit n (shiftBlockwiseCore n ξ η (shiftBlockTensorRows n z)) := by
  rw [scalar_physical_row_sum,Fintype.sum_option]
  have hb (f : Bool → BatchCoreInput K n × (D → K)) :
      ∑ i, f i = f false + f true := by
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    simp
  rw [hb]
  simp only [Option.elim_none,Option.elim_some,shiftBlockBatchRows,Bool.false_eq_true,if_false,
    if_true,LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (scalarPhysicalRows z none, 0) + _ = _
  rw [← batchCoreSplit_F0 n (scalarPhysicalRows z none)] 
  simp only [← map_add]
  apply congrArg (batchCoreSplit n)
  funext g
  rfl

#print axioms shiftBlock_raw_batch_commutes
noncomputable def shiftBlockFirstFactor (n : D → ℕ) (ξ η : ∀ g, Fin (n g+1) → K)
    (t : Σ g, Fin (n g+1) ⊕ Fin (n g)) : Option Bool → K :=
  fun i => match i, t.2 with
  | none, .inl j => -ξ t.1 j
  | none, .inr j => -ξ t.1 j.castSucc
  | some false, .inl j => -η t.1 j
  | some false, .inr j => -η t.1 j.succ
  | some true, _ => 1

noncomputable def shiftBlockSecondFactor (n : D → ℕ) (ξ η : ∀ g, Fin (n g+1) → K)
    (t : Σ g, Fin (n g+1) ⊕ Fin (n g)) : BatchCoreInput K n :=
  Pi.single t.1 (match t.2 with
    | .inl j => Pi.single j 1
    | .inr j => blockRho (ξ t.1) j • Pi.single j.castSucc 1 +
      blockTau (η t.1) j • Pi.single j.succ 1)

set_option maxHeartbeats 900000 in
theorem shiftBlock_scalar_batch_factored_kernel
    (n : D → ℕ) (ξ η : ∀ g, Fin (n g+1) → K)
    (hξ : ∀ g (j : Fin (n g)), ξ g j.succ ≠ ξ g j.castSucc)
    (hη : ∀ g (j : Fin (n g)), η g j.castSucc ≠ η g j.succ) :
    let v := fun t => shiftBlockFirstFactor n ξ η t ⊗ₜ[K] shiftBlockSecondFactor n ξ η t
    let Q := scalarTangentPreRaw (LinearMap.inl K _ _) (shiftBlockBatchRows n ξ η)
    LinearIndependent K v ∧ Submodule.span K (Set.range v) = Q.ker ∧ Function.Surjective Q := by
  classical
  dsimp only
  let e := shiftBlockTensorRows (K := K) n
  let v := fun t => shiftBlockFirstFactor n ξ η t ⊗ₜ[K] shiftBlockSecondFactor n ξ η t
  let r (t : Σ g, Fin (n g+1) ⊕ Fin (n g)) : (g : D) → ShiftBlockRaw K (n g) :=
    Pi.single t.1 (Sum.elim (shiftBlockOrdinary (ξ t.1) (η t.1))
      (shiftBlockAdjacent (ξ t.1) (η t.1)) t.2)
  let P := shiftBlockwiseCore n ξ η
  let Q := scalarTangentPreRaw (LinearMap.inl K _ _) (shiftBlockBatchRows n ξ η)
  have h (t) : e (v t) = r t := by
    funext g
    change (scalarPhysicalRows (v t) none g,
      scalarPhysicalRows (v t) (some false) g,scalarPhysicalRows (v t) (some true) g) = r t g
    simp only [v,scalar_physical_rows_tmul,Pi.smul_apply]
    rcases t with ⟨t,j⟩
    by_cases hh : g = t
    · subst g
      cases j <;> simp [shiftBlockFirstFactor,shiftBlockSecondFactor,r,shiftBlockOrdinary,shiftBlockAdjacent]
    · cases j <;> simp [shiftBlockFirstFactor,shiftBlockSecondFactor,r,Pi.single_eq_of_ne hh]
  obtain ⟨hi,hk,hs⟩ := shiftBlockwiseCore_factored_basis n ξ η hξ hη
  change LinearIndependent K v ∧ Submodule.span K (Set.range v) = Q.ker ∧ Function.Surjective Q
  have hfun : v = e.symm.toLinearMap ∘ r :=
    funext fun t => e.injective (by simpa only [Function.comp_apply,LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using h t)
  have hker : P.ker.map e.symm.toLinearMap = Q.ker := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      change P u = 0 at hu
      change Q (e.symm u) = 0
      rw [shiftBlock_raw_batch_commutes,show shiftBlockTensorRows (K := K) n (e.symm u) = u from e.apply_symm_apply u,hu,map_zero]
    · intro hz
      refine ⟨e z,?_,e.symm_apply_apply z⟩
      change Q z = 0 at hz
      rw [shiftBlock_raw_batch_commutes] at hz
      exact (batchCoreSplit n).injective (by simpa only [map_zero] using hz)
  refine ⟨by rw [hfun]; exact hi.map' e.symm.toLinearMap e.symm.ker,?_,?_⟩
  · rw [hfun,Set.range_comp,←Submodule.map_span,hk,hker]
  · intro z
    obtain ⟨u,hu⟩ := hs ((batchCoreSplit n).symm z)
    refine ⟨e.symm u,?_⟩
    rw [shiftBlock_raw_batch_commutes,show shiftBlockTensorRows (K := K) n (e.symm u) = u from e.apply_symm_apply u, hu,LinearEquiv.apply_symm_apply]

#print axioms shiftBlock_scalar_batch_factored_kernel
end RectangularH3.SharedSpine
