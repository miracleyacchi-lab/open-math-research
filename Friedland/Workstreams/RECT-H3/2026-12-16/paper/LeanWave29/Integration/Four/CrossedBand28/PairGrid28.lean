import PairRoute28
import PairFamily28
import PairGone28
import PairFrame28

namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {m d b : ℕ}

theorem paired_grid (hm : 0<m) (hd : 0<d) (hb : 2≤b)
    (ha : Ready m d (Fin b)) (hc : Ready d m (Fin b)) :
    GridSpan 4 b (b+(m+d)+2) (2*b+(m+d)) := by
  classical
  let se := Fintype.equivFin (Option (Fin b))
  let s (j : Option (Fin b)) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  obtain ⟨g,G,tag,tag',ht,ht',v,w,hv,hw,h₀,h₁⟩ := realize ha hc s hs
  let T := Fin (b-2)
  let U := Bucket m ⊕ Bucket d ⊕ T
  have hU : Fintype.card U=b+(m+d)+2 := by
    simp only [U,T,Bucket,Fintype.card_sum,Fintype.card_fin]
    omega
  have hA : Fintype.card (Labels (Fin b) m)=Fintype.card (Bucket m)+Fintype.card T := by
    simp only [Labels,T,Bucket,Fintype.card_sum,Fintype.card_fin]
    omega
  have hB : Fintype.card (Labels (Fin b) d)=Fintype.card (Bucket d)+Fintype.card T := by
    simp only [Labels,T,Bucket,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨E,hE⟩ := order tag ht hA
  obtain ⟨E',hE'⟩ := order tag' ht' hB
  let x : Bucket m → U := Sum.inl
  let y : Bucket d → U := Sum.inr ∘ Sum.inl
  let z : T → U := Sum.inr ∘ Sum.inr
  have cov (i : U) : i∈Set.range x ∨ i∈Set.range y ∨ i∈Set.range z := by
    rcases i with k|k|k
    · exact Or.inl ⟨k,rfl⟩
    · exact Or.inr (Or.inl ⟨k,rfl⟩)
    · exact Or.inr (Or.inr ⟨k,rfl⟩)
  have rev (i : U) : i∈Set.range y ∨ i∈Set.range x ∨ i∈Set.range z := by
    rcases cov i with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  let a : Fin 4 → A4 := pAxis
  refine size_grid (Fintype.card_fin b) hU (by omega : b+m+(b+d)=2*b+(m+d))
    (a 0) (a 1) (a 2) (a 3) g G s hs v w (face tag E x z) (face tag' E' y z) ?_
  intro F hZ hW hD hB'
  have u := clear_plane hd F g G s hs v w hw _ _ (pAxis ∘ x) tag
    (quotient tag' E' hE' y z tag E x) (ambient tag' E' hE' y z x rev) h₀ hZ hW hD
  have t := clear_plane hm F G g s hs w v hv _ _ (pAxis ∘ y) tag'
    (quotient tag E hE x z tag' E' y) (ambient tag E hE x z y cov) h₁ hW hZ hB'
  apply LinearMap.ext; intro X
  apply LinearMap.ext; intro Y
  apply LinearMap.ext; intro Z
  change F X Y Z=0
  have hp (i : Fin 4) : F (pAxis i) Y Z=0 := by
    fin_cases i
    · exact (t Y Z).1
    · exact (t Y Z).2
    · exact (u Y Z).1
    · exact (u Y Z).2
  rw [p_expand X]
  simp [LinearMap.sum_apply,LinearMap.smul_apply,hp]

#print axioms paired_grid
end
end RectangularH3.OneSided.Many.Pair
