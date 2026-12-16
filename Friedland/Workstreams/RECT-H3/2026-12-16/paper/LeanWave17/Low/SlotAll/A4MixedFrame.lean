import A4TwinFrame
import A4MixedMark

namespace RectangularH3.OneSided.Twin.Mixed
open scoped BigOperators
noncomputable section
variable {P U : Type*} [Fintype U] [DecidableEq U]

abbrev PairIdx := Fin 2 × Fin 2
def W (e : PairIdx ≃ Fin 4) (k : PairIdx) : Third U := thirdW (e k)
def Z (ji : Labels P ≃ U ⊕ PairIdx) (e : PairIdx ≃ Fin 4)
    (tag : Tags P) (m : Weight P) (j : Labels P) : Third U :=
  (ji j).elim (fun u => pAxis (.inr (.inl u))) (fun _ => 0) +
    ∑ u, m j u • W e (u,tag j)

omit [Fintype U] in
theorem Z_mark (pi : P ≃ Fin 2 ⊕ U) (color : P → Fin 2)
    (hc : ∀ d, color (pi.symm (.inl d)) = d)
    (ji : Labels P ≃ U ⊕ PairIdx) (e : PairIdx ≃ Fin 4)
    (tag : Tags P) (m : Weight P) (j : Labels P) :
    Z ji e tag m j - (∑ u, m j u • W e (u,tag j)) ∈
      Submodule.span ℂ (Set.range (thirdI pi color)) := by
  have H := third_mark pi color hc (ji.trans (Equiv.sumCongr (Equiv.refl _) e)) (fun _ => 0) j
  simp only [Z,add_sub_cancel_right]
  simp only [thirdZ,add_sub_cancel_right,Equiv.trans_apply] at H
  cases h : ji j <;> rw [h] at H <;> exact H

theorem Z_ker (ji : Labels P ≃ U ⊕ PairIdx) (e : PairIdx ≃ Fin 4)
    (tag : Tags P) (m : Weight P)
    (ht : ∀ k, tag (ji.symm (.inr k))=k.2)
    (hm : ∀ k d, m (ji.symm (.inr k)) d=if d=k.1 then 1 else 0) :
    (thirdPi (U:=U)).ker ≤ Submodule.span ℂ (Set.range (Z ji e tag m)) := by
  let L := Submodule.span ℂ (Set.range (Z ji e tag m))
  have hZ (j : Labels P) : Z ji e tag m j ∈ L := Submodule.subset_span ⟨j,rfl⟩
  have hW (k : PairIdx) : W e k ∈ L := by
    simpa [Z,ht,hm,ite_smul] using hZ (ji.symm (.inr k))
  have hU (u : U) : pAxis (.inr (.inl u)) ∈ L := by
    let j := ji.symm (.inl u)
    have hj : ∑ k, m j k • W e (k,tag j) ∈ L := L.sum_mem (fun k _ => L.smul_mem _ (hW _))
    simpa [Z,j] using L.sub_mem (hZ j) hj
  intro f hf
  have h0 (d : Fin 2) : f (.inl d)=0 := congrFun hf d
  rw [p_expand f]
  refine L.sum_mem (fun j _ => ?_)
  rcases j with d | u | k
  · rw [h0,zero_smul]; exact L.zero_mem
  · exact L.smul_mem _ (hU u)
  · obtain ⟨i,rfl⟩ := e.surjective k
    exact L.smul_mem _ (hW i)

#print axioms Z_mark
#print axioms Z_ker
end
end RectangularH3.OneSided.Twin.Mixed
