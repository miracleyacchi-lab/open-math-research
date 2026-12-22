import X2ActualWitnessJointTopR21949
import Mathlib.LinearAlgebra.Dimension.Free
namespace RectangularH3.X2
open Module Submodule LinearMap

theorem ordinary_receiver_projection2253 {K I N : Type*} [Field K] [Infinite K]
    [Fintype I] [Fintype N]
    (J : (I→K) →ₗ[K] (N→K)) (hJ : Function.Injective J)
    (T : Submodule K (N→K)) (hT : finrank K (I→K) ≤ finrank K T) :
    ∃ P : (N→K)→ₗ[K](I→K),
      Function.Bijective (P.comp J) ∧ T ⊔ P.ker=⊤ := by
  obtain ⟨F,hF⟩ := (finrank_le_iff_exists_linearMap (R:=K)).mp hT
  let B : (I→K)→ₗ[K](N→K) := T.subtype.comp F
  let banks : Bool→(I→K)→ₗ[K](N→K) := fun t=>if t then B else J
  have hBanks (t : Bool) : Function.Injective (banks t) := by
    cases t
    · exact hJ
    · exact Subtype.val_injective.comp hF
  obtain ⟨P,hP⟩ := actual_witness_joint_top1858 banks hBanks
  have hj : Function.Bijective (P.comp J) := hP false
  have ht : Function.Surjective (P.comp B) := (hP true).2
  refine ⟨P,hj,top_unique ?_⟩
  intro x _
  obtain ⟨w,hw⟩ := ht (P x)
  change P (B w)=P x at hw
  have hm : B w∈T := (F w).2
  have hk : x-B w∈P.ker := by
    rw [LinearMap.mem_ker,map_sub,hw,sub_self]
  exact Submodule.mem_sup.mpr ⟨B w,hm,x-B w,hk,by abel⟩
#print axioms ordinary_receiver_projection2253
end RectangularH3.X2
