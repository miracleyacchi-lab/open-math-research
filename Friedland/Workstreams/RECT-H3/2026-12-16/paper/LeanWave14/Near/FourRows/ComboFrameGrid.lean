import ComboThirdFrame
import ComboChartGrid

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section

theorem four_first_gap_of_combo_frames {b : ℕ} {D : Type} {U : Type*}
    [Fintype D] [Fintype U] [DecidableEq U]
    (pindex : Fin b ≃ Fin 2 ⊕ U) (jindex : Option (Fin b) ≃ U ⊕ Fin 3)
    (we : D ≃ Fin 3) (m : Option (Fin b) → D → ℂ)
    (hm : ∀ k d, m (jindex.symm (.inr (we k))) d = if we d=we k then 1 else 0)
    (color : Fin b → Fin 2) (hc : ∀ d, color (pindex.symm (.inl d)) = d)
    (s : Option (Fin b) → ℂ) (hs : Function.Injective s)
    (lam : Fin b → ℂ) (hl : Function.Injective lam)
    (hG : Contact.Generic (ComboKills m s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+3) (2*b+1) := by
  classical
  let e : ThirdIndex U ≃ Fin (b+3) := Fintype.equivFinOfCardEq (by
    have h := Fintype.card_congr pindex
    simp [ThirdIndex,Fintype.card_sum] at *
    omega)
  let E : Third U ≃ₗ[ℂ] (Fin (b+3) → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  let I := thirdI pindex color
  let W : D → Third U := thirdW ∘ we
  let Z := comboThirdZ jindex we m
  let π := (thirdPi (U:=U)).comp E.symm.toLinearMap
  let S := E.toLinearMap.comp (thirdS (U:=U))
  have ran {Q : Type} (f : Q → Third U) :
      Set.range (E ∘ f) = E.toLinearMap '' Set.range f := Set.range_comp E f
  refine four_first_gap_of_combo_chart (E ∘ I) (E ∘ W) (E ∘ Z) m lam hl s hs hG
    ?_ ?_ color hWitness π S ?_ ?_ ?_
  · intro j
    have h := combo_third_mark pindex color hc jindex we m j
    have hh := Submodule.mem_map_of_mem (f:=E.toLinearMap) h
    have hmap : E (Z j - ∑ k, m j k • W k) = (E ∘ Z) j - ∑ k, m j k • (E ∘ W) k := by
      simp [map_sum]
    change E (Z j - ∑ k, m j k • W k) ∈
      (Submodule.span ℂ (Set.range I)).map E.toLinearMap at hh
    rw [hmap,Submodule.map_span,← ran I] at hh
    exact hh
  · have hW : Set.range W = Set.range (thirdW (U:=U)) := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩; exact ⟨we i,rfl⟩
      · rintro ⟨k,rfl⟩
        obtain ⟨i,rfl⟩ := we.surjective k
        exact ⟨i,rfl⟩
    rw [ran I,ran W, hW,← Set.image_union,← Submodule.map_span E.toLinearMap]
    rw [third_span_iw pindex color hc,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr E.surjective
  · intro f
    change thirdPi (E.symm (E (thirdS f))) = f
    rw [LinearEquiv.symm_apply_apply]
    exact third_section f
  · intro f hf
    have hf' : E.symm f ∈ (thirdPi (U:=U)).ker := hf
    have hm'' := combo_third_ker jindex we m hm hf'
    have hh := Submodule.mem_map_of_mem (f:=E.toLinearMap) hm''
    change E (E.symm f) ∈ (Submodule.span ℂ (Set.range Z)).map E.toLinearMap at hh
    rw [LinearEquiv.apply_symm_apply,Submodule.map_span] at hh
    simpa only [ran] using hh
  · intro p
    change thirdPi (E.symm (E (I p))) = pAxis (color p)
    rw [LinearEquiv.symm_apply_apply,third_i_pi]

#print axioms four_first_gap_of_combo_frames
end
end RectangularH3.OneSided
