import CoreFanMarkedContactRank456

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped TensorProduct

/-- Contract the actual decomposable containment by a functional that
annihilates the older labels but not the conormal kernel. The selected
contact planes then span the exact native contact space. -/
theorem nonfull_contact_cut514 {I C W : Type*} [Fintype I]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup W] [Module ℂ W]
    (z : I → C) (B : I → Submodule ℂ W) (U : Finset I)
    (t : C) (l : Module.Dual ℂ C) (ht : l t = 1)
    (hz : ∀ i, i ∉ U → l (z i)=0)
    (hK : ∀ v : W, t ⊗ₜ[ℂ] v ∈ range (markedContactSum456 z B)) :
    (⨆ i : U, B i.val) = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro v _
  obtain ⟨u,hu⟩ := hK v
  let F : (C ⊗[ℂ] W) →ₗ[ℂ] W :=
    TensorProduct.lift (l.smulRight (LinearMap.id : W →ₗ[ℂ] W))
  have h := congrArg F hu
  change F (∑ i, z i ⊗ₜ[ℂ] (u i : W)) = F (t ⊗ₜ[ℂ] v) at h
  simp only [map_sum,F,TensorProduct.lift.tmul,LinearMap.smulRight_apply,
    LinearMap.smul_apply,LinearMap.id_apply,ht,one_smul] at h
  rw [← h]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i∈U
  · exact Submodule.smul_mem _ _ (le_iSup (fun i : U => B i.val) ⟨i,hi⟩ (u i).property)
  · rw [hz i hi,zero_smul]
    exact Submodule.zero_mem _

#print axioms nonfull_contact_cut514
end RectangularH3.FortyEight.SmallWide
