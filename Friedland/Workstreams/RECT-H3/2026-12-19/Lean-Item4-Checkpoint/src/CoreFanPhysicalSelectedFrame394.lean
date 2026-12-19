import CoreFanPrivateChart370

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
noncomputable section

def physicalSelectedIndex394 {p k : ℕ} (hk : k≤p) : Fin k ≃ FanSelected346 p k where
  toFun i := ⟨Fin.castLE hk i,i.isLt⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem physical_private_frame_relabel394
    {H H' I O : Type} [Fintype I] [Fintype O] [DecidableEq O]
    (e : H' ≃ H) (F : FanPrivate344 H O I) (A : H → Matrix I O ℂ) :
    ∃ E : range (fanPrivateProject344 F A) ≃ₗ[ℂ]
      range (fanPrivateProject344 (F ∘ e) (A ∘ e)),
      ∀ v i, (E v).val i = v.val (e i) := by
  let r := LinearEquiv.funCongrLeft ℂ (Matrix O I ℂ) e
  let S := range (fanPrivateProject344 F A)
  let S' := range (fanPrivateProject344 (F ∘ e) (A ∘ e))
  have h : S.map r.toLinearMap = S' := by
    apply le_antisymm
    · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨r v,rfl⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨_,⟨r.symm v,rfl⟩,?_⟩
      funext i
      change (1-F (e i)*A (e i))*r.symm v (e i) = (1-F (e i)*A (e i))*v i
      rw [show r.symm v (e i) = v i from congrFun (r.apply_symm_apply v) i]
  let q := Submodule.equivMapOfInjective r.toLinearMap r.injective S
  refine ⟨q.trans (LinearEquiv.ofEq _ _ h),?_⟩
  intro v i
  rfl

#print axioms physical_private_frame_relabel394
end
end RectangularH3.FortyEight.SmallWide
