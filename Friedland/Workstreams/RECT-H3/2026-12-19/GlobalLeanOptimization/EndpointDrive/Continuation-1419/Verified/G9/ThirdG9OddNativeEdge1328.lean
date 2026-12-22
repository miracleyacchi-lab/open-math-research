import ThirdG9NativeOrderedEdges1034
import ThirdG9StepBOddGlobal1012

namespace RectangularH3.ThirdG9
noncomputable section

/-- The original chronological pair of terminal donor marks supplies
both literal weighted-column indices; the two orientations do not
introduce two donors or two independent raw points. -/
theorem g9_odd_native_edge1328 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 2≤t) (d : Fin v) :
    let own := g9NativePhysicalOwners0331 hR hc
    let key := g9NativeChronologicalKey0453 hR
    let i := g9NativeWeightLabel0922 hR (by omega) d 1
    let j := g9NativeWeightLabel0922 hR (by omega) d 0
    let S := G9NativeOrderedEdges1034 own key
    let l := fun e : S => (g9_native_weighted_pick1034 own key e).earlier
    let k := fun e : S => (g9_native_weighted_pick1034 own key e).later
    let d := fun e : S => (g9_native_weighted_pick1034 own key e).reverse
    ∃ eP eQ : S, (l eP=i ∧ l eQ=i) ∧ (k eP=j ∧ k eQ=j) ∧
      (d eP=true ∧ d eQ=false) := by
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let i := g9NativeWeightLabel0922 hR (by omega) d 1
  let j := g9NativeWeightLabel0922 hR (by omega) d 0
  have ho : own i=own j :=
    (g9_native_t_labels_owner0453 hR hc d _).trans (g9_native_t_labels_owner0453 hR hc d _).symm
  have hk : key i < key j := by
    change (g9NativeChronologicalKey0453 hR
      (g9_native_t_labels0453 hR d ⟨t-1-1,by omega⟩)).val <
      (g9NativeChronologicalKey0453 hR
      (g9_native_t_labels0453 hR d ⟨t-1-0,by omega⟩)).val
    rw [g9_native_chronological_t_key0453,g9_native_chronological_t_key0453]
    simp only
    omega
  let e : {q : Fin R × Fin R // key q.1 < key q.2 ∧ own q.1=own q.2} :=
    ⟨(i,j),hk,ho⟩
  exact ⟨(e,true),(e,false),⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

end
end RectangularH3.ThirdG9
