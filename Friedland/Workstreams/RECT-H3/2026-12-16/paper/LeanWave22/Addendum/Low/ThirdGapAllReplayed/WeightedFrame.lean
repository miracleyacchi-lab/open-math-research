import A4ManyFrame
import WeightedMark

namespace RectangularH3.OneSided.Many.Weighted
open scoped BigOperators
noncomputable section
variable {m : ℕ} {P V : Type*} [Fintype V] [DecidableEq V]

def weightedZ (ji : Labels P m ≃ V ⊕ Bucket m)
    (weight : Weight P (Bucket m) m) (j : Labels P m) : Third V m :=
  (ji j).elim (fun u => pAxis (.inr (.inl u))) (fun _ => 0) +
    ∑ u, weight j u • thirdW u

omit [Fintype V] in
theorem weightedMark (pi : P ≃ Fin 2 ⊕ V) (color : P → Fin 2)
    (hc : ∀ d, color (pi.symm (.inl d)) = d)
    (ji : Labels P m ≃ V ⊕ Bucket m)
    (weight : Weight P (Bucket m) m) (j : Labels P m) :
    weightedZ ji weight j - (∑ u, weight j u • thirdW u) ∈
      Submodule.span ℂ (Set.range (thirdI pi color)) := by
  have H := third_mark pi color hc ji (fun _ => .inl 0) j
  simpa [weightedZ,thirdZ] using H

theorem weightedKer (ji : Labels P m ≃ V ⊕ Bucket m)
    (weight : Weight P (Bucket m) m)
    (hm : ∀ k d, weight (ji.symm (.inr k)) d=if d=k then 1 else 0) :
    (thirdPi (U:=V) (m:=m)).ker ≤ Submodule.span ℂ (Set.range (weightedZ ji weight)) := by
  let L := Submodule.span ℂ (Set.range (weightedZ ji weight))
  have hZ (j : Labels P m) : weightedZ ji weight j ∈ L := Submodule.subset_span ⟨j,rfl⟩
  have hW (k : Bucket m) : thirdW k ∈ L := by
    simpa [weightedZ,hm,ite_smul] using hZ (ji.symm (.inr k))
  have hV (u : V) : pAxis (.inr (.inl u)) ∈ L := by
    let j := ji.symm (.inl u)
    have hj : ∑ k, weight j k • thirdW k ∈ L := L.sum_mem (fun k _ => L.smul_mem _ (hW k))
    simpa [weightedZ,j] using L.sub_mem (hZ j) hj
  intro f hf
  have h0 (d : Fin 2) : f (.inl d)=0 := congrFun hf d
  rw [p_expand f]
  refine L.sum_mem (fun j _ => ?_)
  rcases j with d | u | k
  · rw [h0,zero_smul]; exact L.zero_mem
  · exact L.smul_mem _ (hV u)
  · exact L.smul_mem _ (hW k)

#print axioms weightedMark
#print axioms weightedKer
end
end RectangularH3.OneSided.Many.Weighted
