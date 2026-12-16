import ThirdFrame
import ComboConormal

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {P U J D : Type*} [Fintype U] [DecidableEq U] [Fintype D]

def comboThirdZ (jindex : J ≃ U ⊕ Fin 3) (e : D ≃ Fin 3) (m : J → D → ℂ) (j : J) :
    Third U :=
  (jindex j).elim (fun u => pAxis (.inr (.inl u))) (fun _ => 0) +
    ∑ k, m j k • thirdW (e k)

omit [Fintype U] in
theorem combo_third_mark (pindex : P ≃ Fin 2 ⊕ U) (color : P → Fin 2)
    (hc : ∀ d, color (pindex.symm (.inl d)) = d)
    (jindex : J ≃ U ⊕ Fin 3) (e : D ≃ Fin 3) (m : J → D → ℂ) (j : J) :
    comboThirdZ jindex e m j - (∑ k, m j k • thirdW (e k)) ∈
      Submodule.span ℂ (Set.range (thirdI pindex color)) := by
  have H := third_mark pindex color hc jindex (fun _ => 0) j
  simpa [thirdZ,comboThirdZ] using H

theorem combo_third_ker (jindex : J ≃ U ⊕ Fin 3) (e : D ≃ Fin 3) (m : J → D → ℂ)
    (hm : ∀ k d, m (jindex.symm (.inr (e k))) d = if e d=e k then 1 else 0) :
    (thirdPi (U:=U)).ker ≤ Submodule.span ℂ (Set.range (comboThirdZ jindex e m)) := by
  classical
  let L := Submodule.span ℂ (Set.range (comboThirdZ jindex e m))
  have hZ (j : J) : comboThirdZ jindex e m j ∈ L := Submodule.subset_span ⟨j,rfl⟩
  have hW (k : Fin 3) : thirdW k ∈ L := by
    obtain ⟨k,rfl⟩ := e.surjective k
    have hx := hZ (jindex.symm (.inr (e k)))
    simpa [comboThirdZ,hm,Equiv.apply_eq_iff_eq,ite_smul] using hx
  have hU (u : U) : pAxis (.inr (.inl u)) ∈ L := by
    let j := jindex.symm (.inl u)
    have hj : ∑ k, m j k • thirdW (e k) ∈ L := L.sum_mem (fun k _ => L.smul_mem _ (hW (e k)))
    simpa [comboThirdZ,j] using L.sub_mem (hZ j) hj
  intro f hf
  have h0 (d : Fin 2) : f (.inl d)=0 := congrFun hf d
  rw [p_expand f]
  refine L.sum_mem (fun j _ => ?_)
  rcases j with d | u | k
  · rw [h0,zero_smul]; exact L.zero_mem
  · exact L.smul_mem _ (hU u)
  · exact L.smul_mem _ (hW k)

#print axioms combo_third_ker
end
end RectangularH3.OneSided
