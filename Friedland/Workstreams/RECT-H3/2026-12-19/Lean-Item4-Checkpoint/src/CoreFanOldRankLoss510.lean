import CoreFanMarkedContactRank456
import CoreFanOldLiftRank456
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Matrix
open scoped TensorProduct
noncomputable section

theorem labelled_lift_eq510 {C W I : Type*}
    [AddCommGroup C] [Module ℂ C] [AddCommGroup W] [Module ℂ W]
    (z : I → C) (B : I → Submodule ℂ W) :
    labelledLift456 z B = labelledContactTensor403 (fun i => Submodule.span ℂ {z i}) B := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,u,rfl⟩
    exact Submodule.subset_span ⟨i,⟨z i,Submodule.subset_span (Set.mem_singleton _)⟩,u,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,t,u,rfl⟩
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp t.property
    rw [← hk,TensorProduct.smul_tmul]
    apply Submodule.subset_span
    exact ⟨i,k • u,rfl⟩

theorem old_rank_loss510 {c r : ℕ} {V W : Type*}
    [Fintype V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (G : Matrix V (Fin c) ℂ) (z : Fin r → Fin c → ℂ) (B : Fin r → Submodule ℂ W)
    (hK : ker (TensorProduct.map G.mulVecLin.rangeRestrict (LinearMap.id : W →ₗ[ℂ] W)) ≤
      range (markedContactSum456 z B)) :
    finrank ℂ (labelledContactTensor403
      (fun i => Submodule.span ℂ {G.mulVecLin.rangeRestrict (z i)}) B) +
      (c-G.rank)*finrank ℂ W =
    finrank ℂ (labelledContactTensor403 (fun i => Submodule.span ℂ {z i}) B) := by
  have hF : range (markedContactSum456 z B) = labelledLift456 z B := by
    rw [labelled_lift_eq510,range_markedContactSum456]
  have h := actual_old_lift_rank456 G.mulVecLin.rangeRestrict (LinearMap.range_eq_top.mp G.mulVecLin.range_rangeRestrict) z B
    (markedContactSum456 z B) hF hK
  have hRaw := marked_contact_rank_nullity456 z B
  rw [labelled_lift_eq510,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    Module.finrank_pi_fintype] at h
  change finrank ℂ (labelledContactTensor403
      (fun i => Submodule.span ℂ {G.mulVecLin.rangeRestrict (z i)}) B) +
      finrank ℂ (ker (markedContactSum456 z B)) +
      (c-G.rank)*finrank ℂ W = ∑ i, finrank ℂ (B i) at h
  omega

#print axioms old_rank_loss510
end
end RectangularH3.FortyEight.SmallWide
