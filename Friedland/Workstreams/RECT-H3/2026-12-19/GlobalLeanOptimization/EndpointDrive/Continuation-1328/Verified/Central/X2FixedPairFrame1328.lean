import X2PrimaryIncidence0857

namespace RectangularH3.X2
open Submodule Module
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

private noncomputable def pairSum1328 (W C : Submodule K E) (h : Disjoint W C) :
    (W × C) ≃ₗ[K] (W ⊔ C : Submodule K E) := by
  let L : W × C →ₗ[K] (W ⊔ C : Submodule K E) :=
    (W.subtype.coprod C.subtype).codRestrict _ (fun x =>
      Submodule.mem_sup.mpr ⟨x.1,x.1.2,x.2,x.2.2,rfl⟩)
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro x y he
    have hd : (x.1 : E) - y.1 = (y.2 : E) - x.2 := by
      have ee : (x.1 : E) + x.2 = (y.1 : E) + y.2 := congrArg Subtype.val he
      calc
        (x.1 : E) - y.1 = ((x.1 : E) + x.2 - (y.1 + y.2)) + (y.2 - x.2) := by abel
        _ = _ := by rw [ee,sub_self,zero_add]
    have hz := Submodule.disjoint_def.mp h _
      (W.sub_mem x.1.2 y.1.2) (hd.symm ▸ C.sub_mem y.2.2 x.2.2)
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hz))
      (Subtype.ext (sub_eq_zero.mp (hd.symm.trans hz)).symm)
  · intro z
    obtain ⟨w,hw,c,hc,he⟩ := Submodule.mem_sup.mp z.2
    exact ⟨(⟨w,hw⟩,⟨c,hc⟩),Subtype.ext he⟩

/-- Comparison of two specified disjoint incidence flags in the same
marked owner coordinate space. No underlying ambient plane is replaced. -/
theorem x2_fixed_pair_frame1328 (W C N B : Submodule K E)
    (hWC : Disjoint W C) (hNB : Disjoint N B)
    (hW : finrank K W = finrank K N) (hC : finrank K C = finrank K B) :
    ∃ F : E ≃ₗ[K] E, W.map F.toLinearMap = N ∧ C.map F.toLinearMap = B := by
  let Ew : W ≃ₗ[K] N := LinearEquiv.ofFinrankEq _ _ hW
  let Ec : C ≃ₗ[K] B := LinearEquiv.ofFinrankEq _ _ hC
  let H := (pairSum1328 W C hWC).symm ≪≫ₗ
    LinearEquiv.prodCongr Ew Ec ≪≫ₗ pairSum1328 N B hNB
  obtain ⟨F,hF⟩ := Submodule.exists_linearEquiv_restrict_eq H
  have fw (w : W) : F (w : E) = (Ew w : E) := by
    have hw : pairSum1328 W C hWC (w,0) = ⟨w,(show W ≤ W ⊔ C from le_sup_left) w.2⟩ := by
      apply Subtype.ext
      change _ + (0:E) = _
      simp
    rw [← hF ⟨w,(show W ≤ W ⊔ C from le_sup_left) w.2⟩, ← hw]
    change ((pairSum1328 N B hNB)
      ((LinearEquiv.prodCongr Ew Ec) ((pairSum1328 W C hWC).symm
        (pairSum1328 W C hWC (w,0)))) : E) = _
    rw [LinearEquiv.symm_apply_apply]
    change (Ew w : E) + (Ec 0 : B) = _
    simp
  have fc (c : C) : F (c : E) = (Ec c : E) := by
    have hc : pairSum1328 W C hWC (0,c) = ⟨c,(show C ≤ W ⊔ C from le_sup_right) c.2⟩ := by
      apply Subtype.ext
      change (0:E) + _ = _
      simp
    rw [← hF ⟨c,(show C ≤ W ⊔ C from le_sup_right) c.2⟩, ← hc]
    change ((pairSum1328 N B hNB)
      ((LinearEquiv.prodCongr Ew Ec) ((pairSum1328 W C hWC).symm
        (pairSum1328 W C hWC (0,c)))) : E) = _
    rw [LinearEquiv.symm_apply_apply]
    change ((Ew 0 : N) : E) + (Ec c : E) = _
    simp
  refine ⟨F,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [show F.toLinearMap w = (Ew ⟨w,hw⟩ : E) from fw ⟨w,hw⟩]
      exact (Ew ⟨w,hw⟩).2
    · intro hz
      obtain ⟨w,hw⟩ := Ew.surjective ⟨z,hz⟩
      exact ⟨w,w.2,(fw w).trans (congrArg Subtype.val hw)⟩
  · ext z
    constructor
    · rintro ⟨c,hc,rfl⟩
      rw [show F.toLinearMap c = (Ec ⟨c,hc⟩ : E) from fc ⟨c,hc⟩]
      exact (Ec ⟨c,hc⟩).2
    · intro hz
      obtain ⟨c,hc⟩ := Ec.surjective ⟨z,hz⟩
      exact ⟨c,c.2,(fc c).trans (congrArg Subtype.val hc)⟩

#print axioms x2_fixed_pair_frame1328
end RectangularH3.X2
