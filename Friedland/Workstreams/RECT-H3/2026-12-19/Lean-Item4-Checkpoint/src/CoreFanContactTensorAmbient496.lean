import CoreFanActualOuterAxis492

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module MvPolynomial
open scoped TensorProduct
noncomputable section

theorem contact_tensor_axis_rank496 {I P W S : Type*} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup S] [Module ℂ S]
    (e : P →ₗ[ℂ] W) (he : Function.Injective e)
    (A : I → Submodule ℂ P) (B : I → Submodule ℂ S) :
    finrank ℂ (labelledContactTensor403 A B) =
      finrank ℂ (labelledContactTensor403 (fun i => (A i).map e) B) := by
  let F := TensorProduct.map e (LinearMap.id : S →ₗ[ℂ] S)
  obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  let G := TensorProduct.map g (LinearMap.id : S →ₗ[ℂ] S)
  have hGF : G.comp F=LinearMap.id := by
    apply TensorProduct.ext'
    intro p s
    have h : g (e p)=p := LinearMap.congr_fun hg p
    simp [G,F,h]
  have hi : Function.Injective F :=
    Function.LeftInverse.injective (fun x => LinearMap.congr_fun hGF x)
  let L := labelledContactTensor403 A B
  have hM : L.map F = labelledContactTensor403 (fun i => (A i).map e) B := by
    unfold L labelledContactTensor403
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨w,⟨i,p,q,rfl⟩,rfl⟩
      exact ⟨i,⟨e p,Submodule.mem_map_of_mem p.property⟩,q,by simp [F]⟩
    · rintro ⟨i,p,q,rfl⟩
      obtain ⟨w,hw,heq⟩ := p.property
      exact ⟨w ⊗ₜ[ℂ] (q : S),⟨i,⟨w,hw⟩,q,rfl⟩,by simp [F,heq]⟩
  have hR : range (F.comp L.subtype)= L.map F := by rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [← hM,← hR]
  exact (LinearMap.finrank_range_of_inj (f := F.comp L.subtype)
    (hi.comp Subtype.val_injective)).symm

#print axioms contact_tensor_axis_rank496
end
end RectangularH3.FortyEight.SmallWide
