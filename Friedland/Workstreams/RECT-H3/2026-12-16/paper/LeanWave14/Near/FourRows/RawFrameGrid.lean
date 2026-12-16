import ThirdFrame
import RawChartGrid

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section

theorem four_first_gap_of_raw_frames {b : ℕ} {T U : Type*}
    [Fintype U] [DecidableEq U]
    (pindex : Fin b ≃ Fin 2 ⊕ U) (jindex : Option (Fin b) ≃ U ⊕ Fin 3)
    (recv : Fin 3 → T → Option (Fin b)) (mark : Option (Fin b) → Fin 3)
    (hm : ∀ k, mark (jindex.symm (.inr k)) = k)
    (hm' : ∀ k i, mark (recv k i) = k)
    (color : Fin b → Fin 2) (hc : ∀ d, color (pindex.symm (.inl d)) = d)
    (s : Option (Fin b) → ℂ) (hs : Function.Injective s)
    (lam : Fin b → ℂ) (hl : Function.Injective lam)
    (hG : ∀ k, Contact.Generic (MarkBlock (recv k) s lam))
    (hWitness : ∃ v, HKills color s v) :
    GridSpan 4 b (b+3) (2*b+1) := by
  classical
  let e : ThirdIndex U ≃ Fin (b+3) := Fintype.equivFinOfCardEq (by
    have h := Fintype.card_congr pindex
    simp [ThirdIndex,Fintype.card_sum] at *
    omega)
  let E : Third U ≃ₗ[ℂ] (Fin (b+3) → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  let I := thirdI pindex color
  let W : Fin 3 → Third U := thirdW
  let Z := thirdZ jindex mark
  let π := (thirdPi (U:=U)).comp E.symm.toLinearMap
  let S := E.toLinearMap.comp (thirdS (U:=U))
  have ran {Q : Type} (f : Q → Third U) :
      Set.range (E ∘ f) = E.toLinearMap '' Set.range f := Set.range_comp E f
  refine four_first_gap_of_raw_chart (E ∘ I) (E ∘ W) (E ∘ Z) recv lam hl s hs hG
    ?_ ?_ color hWitness π S ?_ ?_ ?_
  · intro k i
    change E (Z (recv k i)) - E (W k) ∈ _
    rw [← map_sub,ran,← Submodule.map_span E.toLinearMap]
    apply Submodule.mem_map_of_mem
    have h := third_mark pindex color hc jindex mark (recv k i)
    simpa [I,W,Z,hm' k i] using h
  · rw [ran,ran,← Set.image_union,← Submodule.map_span E.toLinearMap]
    rw [third_span_iw pindex color hc,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr E.surjective
  · intro f
    change thirdPi (E.symm (E (thirdS f))) = f
    rw [LinearEquiv.symm_apply_apply]
    exact third_section f
  · intro f hf
    have hf' : E.symm f ∈ (thirdPi (U:=U)).ker := hf
    have hm'' := third_ker jindex mark hm hf'
    have hh := Submodule.mem_map_of_mem (f:=E.toLinearMap) hm''
    change E (E.symm f) ∈ (Submodule.span ℂ (Set.range Z)).map E.toLinearMap at hh
    rw [LinearEquiv.apply_symm_apply,Submodule.map_span] at hh
    simpa only [ran] using hh
  · intro p
    change thirdPi (E.symm (E (I p))) = pAxis (color p)
    rw [LinearEquiv.symm_apply_apply,third_i_pi]

#print axioms four_first_gap_of_raw_frames
end
end RectangularH3.OneSided
