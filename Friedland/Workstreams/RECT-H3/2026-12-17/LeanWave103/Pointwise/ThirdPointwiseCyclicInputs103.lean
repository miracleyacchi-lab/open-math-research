import ThirdPointwiseExactHall103

namespace RectangularH3.ThirdGap.Pointwise
open scoped BigOperators

def owners (u : Cert) (i : Fin u.a) := M u i.val
def ownerClass (u : Cert) (i : Fin u.a) : Fin 2 :=
  if D u i.val=1 then 0 else 1
def classWeight (j : Fin 2) := j.val+1

theorem ownerClass_weight {u : Cert} (h : PointwiseFacts u) (i : Fin u.a) :
    classWeight (ownerClass u i)=D u i.val := by
  rcases (checked_row h i.isLt).2.2.2.1 with h₁|h₂
  · simp [ownerClass,classWeight,h₁]
  · simp [ownerClass,classWeight,h₂]

theorem classWeight_options (j : Fin 2) : classWeight j=1 ∨ classWeight j=2 := by
  have hh := j.isLt
  unfold classWeight
  omega

noncomputable def finiteClassEnumeration (u : Cert) (h : PointwiseFacts u) (j : Fin 2) :
    Fin (senderIndices u (classWeight j)).length ≃ {i : Fin u.a // ownerClass u i=j} :=
  (classEnumeration u (classWeight j)).trans (Equiv.subtypeEquivRight (fun i => by
    rw [← ownerClass_weight h i]
    exact ⟨fun e => Fin.ext (Nat.succ.inj e),fun e => congrArg classWeight e⟩))

theorem finiteClassEnumeration_marks (u : Cert) (h : PointwiseFacts u) (j : Fin 2)
    (i : Fin (senderIndices u (classWeight j)).length) :
    (finiteClassEnumeration u h j i).val = (classEnumeration u (classWeight j) i).val :=
  rfl

theorem exact_quotas103 {u : Cert} (h : PointwiseFacts u) (i : Fin u.a) :
    X u i.val ≤ receiverQ u 1 i.val+2*receiverQ u 2 i.val ∧
    2*ceil (receiverQ u 1 i.val) (e u i.val)+3*ceil (receiverQ u 2 i.val) (e u i.val) ≤ K u i.val := by
  let row : Row := ⟨i.val,M u i.val,D u i.val,K u i.val,e u i.val,Xplus u i.val,X u i.val,bit u i.val⟩
  let entry : Row × Nat × Nat := (row,receiverZ u i.val,receiverQ₂ u i.val)
  have hi : row ∈ rows u := List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
  have hz : entry ∈ targetRows u := List.mem_map.mpr ⟨row,hi,rfl⟩
  have facts := h.2.2.1 entry hz
  exact facts.2

theorem rotate_val_eq103 {u : Cert} (ha : 2 ≤ u.a) (i : Fin u.a) :
    (finRotate u.a i).val=next u i.val := by
  let _ : NeZero u.a := ⟨by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<u.a)]
  rfl

theorem prev_val_eq103 {u : Cert} (ha : 2 ≤ u.a) (i : Fin u.a) :
    ((finRotate u.a).symm i).val=prev u i.val := by
  let _ : NeZero u.a := ⟨by omega⟩
  rw [finRotate_symm_apply,Fin.val_sub,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<u.a)]
  unfold prev
  congr 1
  omega

theorem exact_owner_total103 {u : Cert} (h : PointwiseFacts u) : (∑ i, owners u i)=R u := by
  have hh := h.1.2.2.2.2.2.1
  simp only [rows,List.map_map,Function.comp_def] at hh
  rw [← List.sum_ofFn]
  have hh' : List.ofFn (owners u) = (List.range u.a).map (M u) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [owners]
  rwa [hh',eq_comm]

theorem exact_cyclic_row103 {u : Cert} (h : PointwiseFacts u) (i : Fin u.a) :
    0<owners u i ∧ owners u i<u.b ∧
    u.b ≤ owners u i+owners u ((finRotate u.a).symm i) ∧
    5 ≤ c u-(owners u i+owners u ((finRotate u.a).symm i)) ∧
    classWeight (ownerClass u i) = owners u i-(u.b-owners u (finRotate u.a i)) := by
  have ha : 2≤u.a := by have hh := h.1.1; omega
  have h₁ := checked_row h i.isLt
  have hprev := checked_row h ((finRotate u.a).symm i).isLt
  have hnext : next u ((finRotate u.a).symm i).val=i.val :=
    (rotate_val_eq103 ha ((finRotate u.a).symm i)).symm.trans
      (congrArg Fin.val ((finRotate u.a).apply_symm_apply i))
  have hb : u.b ≤ owners u i+owners u ((finRotate u.a).symm i) := by
    have hh := hprev.2.2.2.2.1
    rw [hnext] at hh
    exact Nat.add_comm _ _ ▸ hh
  refine ⟨h₁.1,?_,hb,?_,?_⟩
  · have hk := h₁.2.1
    unfold K owners at *
    omega
  · rw [owners,owners,prev_val_eq103 ha]
    exact h₁.2.2.1
  · rw [ownerClass_weight h, owners, owners,rotate_val_eq103 ha]
    unfold D
    have hn := (checked_row h (finRotate u.a i).isLt).2.1
    rw [rotate_val_eq103 ha] at hn
    unfold K at hn
    omega

#print axioms finiteClassEnumeration_marks
#print axioms exact_quotas103
#print axioms exact_owner_total103
#print axioms exact_cyclic_row103
end RectangularH3.ThirdGap.Pointwise
