import X2CommonOutgoing77_0330

namespace RectangularH3.X2
open Submodule LinearMap Module

variable {K E H : Type*} [Field K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup H] [Module K H]

/-- Choose the exceptional secondary coefficient space inside the same
actual W, complementary to the killed W′. The same star diagonal and
outgoing projection are injective on WC; no new receiver is chosen. -/
theorem x2_actual_star_complement1328
    (W W' : Submodule K E) (hWP : W' ≤ W)
    (Dstar : E →ₗ[K] E) (hD : Function.Injective Dstar)
    (Y : E →ₗ[K] H) (hStar : Y.ker ⊓ W.map Dstar = W'.map Dstar) :
    ∃ WC : Submodule K E,
      W' ⊔ WC = W ∧ Disjoint W' WC ∧
      (∀ w : W', Y (Dstar w) = 0) ∧
      Function.Injective ((Y.comp Dstar).comp WC.subtype) ∧
      finrank K WC = finrank K W - finrank K W' := by
  let Wp : Submodule K W := W'.submoduleOf W
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl Wp
  let WC := C.map W.subtype
  have hp : Wp.map W.subtype = W' := by
    rw [show Wp = W'.comap W.subtype from rfl,Submodule.map_comap_eq,range_subtype,
      inf_of_le_right hWP]
  have hc : W' ⊔ WC = W := by
    change W' ⊔ C.map W.subtype = _
    rw [← hp, ← Submodule.map_sup, hC.sup_eq_top, Submodule.map_subtype_top]
  have hDis : Disjoint W' WC := by
    rw [← hp]
    exact Submodule.disjoint_map Subtype.val_injective hC.disjoint
  have hCle : WC ≤ W := Submodule.map_subtype_le W C
  have hkill (w : W') : Y (Dstar w) = 0 := by
    have hw : Dstar w ∈ W'.map Dstar := ⟨w,w.2,rfl⟩
    rw [← hStar] at hw
    exact hw.1
  have hi : Function.Injective ((Y.comp Dstar).comp WC.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hv' : Dstar v ∈ Y.ker ⊓ W.map Dstar := ⟨hv,⟨v,hCle v.2,rfl⟩⟩
    rw [hStar] at hv'
    obtain ⟨w,hw,he⟩ := hv'
    have hvW : (v:E) ∈ W' := hD he ▸ hw
    exact Subtype.ext (Submodule.disjoint_def.mp hDis _ hvW v.2)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W' WC
  rw [hc,hDis.eq_bot,finrank_bot,add_zero] at hdim
  exact ⟨WC,hc,hDis,hkill,hi,by omega⟩

#print axioms x2_actual_star_complement1328
end RectangularH3.X2
