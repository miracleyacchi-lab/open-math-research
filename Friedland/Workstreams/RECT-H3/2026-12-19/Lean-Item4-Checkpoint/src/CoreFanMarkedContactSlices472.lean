import CoreFanMarkedContactRank456

namespace RectangularH3.FortyEight.SmallWide
open LinearMap
open scoped TensorProduct
noncomputable section

theorem marked_contact_slices472 {I K S : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    [AddCommGroup S] [Module ℂ S]
    (z : I → K → ℂ) (B : I → Submodule ℂ S) (u : (i : I) → B i) :
    u ∈ ker (markedContactSum456 z B) ↔ ∀ k, (∑ i, z i k • (u i : S)) = 0 := by
  classical
  rw [mem_ker]
  change (∑ i, z i ⊗ₜ[ℂ] (u i : S)) = 0 ↔ _
  constructor
  · intro h k
    let f : ((K → ℂ) ⊗[ℂ] S) →ₗ[ℂ] S :=
      TensorProduct.lift ((LinearMap.proj k).smulRight (LinearMap.id : S →ₗ[ℂ] S))
    have hf := congrArg f h
    simp only [map_sum,map_zero,f,TensorProduct.lift.tmul,LinearMap.smulRight_apply,
      LinearMap.proj_apply,LinearMap.smul_apply,LinearMap.id_apply] at hf
    exact hf
  · intro h
    have hz (i : I) : (∑ k, z i k • Pi.single k (1 : ℂ)) = z i := by
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    calc
      (∑ i, z i ⊗ₜ[ℂ] (u i : S)) =
          ∑ i, ∑ k, Pi.single k (1 : ℂ) ⊗ₜ[ℂ] (z i k • (u i : S)) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = (∑ k, z i k • Pi.single k (1 : ℂ)) ⊗ₜ[ℂ] (u i : S) :=
            congrArg (fun w => w ⊗ₜ[ℂ] (u i : S)) (hz i).symm
          _ = _ := by simp only [TensorProduct.sum_tmul,TensorProduct.smul_tmul,
            TensorProduct.tmul_smul]
      _ = ∑ k, Pi.single k (1 : ℂ) ⊗ₜ[ℂ] (∑ i, z i k • (u i : S)) := by
        rw [Finset.sum_comm]
        simp only [TensorProduct.tmul_sum]
      _ = 0 := by simp [h]

#print axioms marked_contact_slices472
end
end RectangularH3.FortyEight.SmallWide
