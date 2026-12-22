import X2OntoRefinement0245

namespace RectangularH3.X2
open Submodule Module LinearMap
variable {k E H V : Type*} [Field k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V]

/-- Preserve the exceptional owner's original projection and adjacent
intersection in one physical lift, keeping the receiver and next plane fixed. -/
theorem x2_exceptional_owner_exact1140 (Ui : Submodule k H) (W : Submodule k E)
    (P : H →ₗ[k] V) (Y : E →ₗ[k] V)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hDim : finrank k (E ⧸ W) ≤ finrank k (H ⧸ Ui))
    (hW : ∀ x ∈ W, Y x = 0 → x = 0) :
    ∃ J : E →ₗ[k] H, Function.Injective J ∧ P.comp J = Y ∧
      LinearMap.ker (Ui.mkQ.comp J) = W := by
  obtain ⟨e,he⟩ := finrank_le_iff_exists_linearMap.mp hDim
  let q := e.comp W.mkQ
  obtain ⟨a,ha⟩ := (P.comp Ui.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hP)
  obtain ⟨b,hb⟩ := Ui.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr Ui.mkQ_surjective)
  let A := Ui.subtype.comp a
  let J := b.comp q + A.comp (Y - P.comp (b.comp q))
  have hA (v : V) : P (A v) = v := LinearMap.congr_fun ha v
  have hA0 (v : V) : Ui.mkQ (A v) = 0 := by
    have h : A v ∈ Ui := (a v).property
    rwa [← Ui.ker_mkQ] at h
  have hPY (x : E) : P (J x) = Y x := by
    change P (b (q x) + A (Y x - P (b (q x)))) = Y x
    rw [map_add,hA]
    abel
  have hQ (x : E) : Ui.mkQ (J x) = q x := by
    change Ui.mkQ (b (q x) + A (Y x - P (b (q x)))) = q x
    rw [map_add,hA0,add_zero]
    exact LinearMap.congr_fun hb (q x)
  have hK : LinearMap.ker (Ui.mkQ.comp J) = W := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hQ,← W.ker_mkQ,LinearMap.mem_ker]
    change e (W.mkQ x) = 0 ↔ W.mkQ x = 0
    constructor
    · intro h
      exact he (h.trans (map_zero e).symm)
    · intro h
      rw [h,map_zero]
  refine ⟨J,LinearMap.ker_eq_bot.mp ?_,LinearMap.ext hPY,hK⟩
  apply le_antisymm _ bot_le
  intro x hx
  have hxJ : J x = 0 := hx
  have hqx : x ∈ LinearMap.ker (Ui.mkQ.comp J) := by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hxJ,map_zero]
  rw [hK] at hqx
  have hy : Y x = 0 := by rw [← hPY,hxJ,map_zero]
  rw [hW x hqx hy]
  exact Submodule.zero_mem _

end RectangularH3.X2
