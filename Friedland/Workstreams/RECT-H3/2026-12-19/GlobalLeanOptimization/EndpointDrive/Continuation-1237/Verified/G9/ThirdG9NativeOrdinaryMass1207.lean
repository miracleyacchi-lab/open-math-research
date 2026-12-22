import ThirdG9NativeFibreMass1034
import ThirdG9SpecialFibreMass1207

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

private theorem g9_ordinary_false_mass1207 (n : ℕ) :
    g8OneWayStarMass0203 (List.ofFn (fun _ : Fin n => false))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ]; simpa [g8OneWayStarMass0203] using ih

/-- The allocator's exact paid weight is the one-way mass of the
chronological retained book for this native ordinary receiver. Empty
selected fibres for all ordinary sources contribute zero, while the
special donor uses its shorter s-profile. -/
theorem g9_native_ordinary_mass1207 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 0<t) (j : Fin u)
    (chosen : Finset (Fin R))
    (hDonors : ∀ x∈chosen, u≤(g9NativePhysicalOwners0331 hR hc x).val) :
    let own := g9NativePhysicalOwners0331 hR hc
    let key := g9NativeChronologicalKey0453 hR
    let P := g9NativeSingletonReceiver0922 hc j
    let S := Finset.univ.filter (fun i => own i≠P)
    let ord := g9RestrictedChronological0453 key S
    let part := fun k : ℕ => if hk : k<S.card then own (ord ⟨k,hk⟩).val else P
    let sel := fun k : ℕ => ∃ i : Fin S.card, i.val=k ∧ (ord i).val∈chosen
    (∑ p, g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel p)) =
      ∑ x∈chosen,g9NativeTwoSizeWeight0945 hR hc x := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let P := g9NativeSingletonReceiver0922 hc j
  let S := Finset.univ.filter (fun i => own i≠P)
  let ord := g9RestrictedChronological0453 key S
  let part := fun k : ℕ => if hk : k<S.card then own (ord ⟨k,hk⟩).val else P
  let sel := fun k : ℕ => ∃ i : Fin S.card, i.val=k ∧ (ord i).val∈chosen
  let mass := fun p => g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel p)
  let wt := g9NativeTwoSizeWeight0945 hR hc
  let w := fun i : Fin R => if i∈chosen then wt i else 0
  have hRead (i : Fin S.card) : part i.val=own (ord i).val := by
    simp [part,i.isLt]
  have hlim (i : Fin R) (hi : u≤(own i).val) : i∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro h
    rw [h] at hi
    change u≤j.val at hi
    omega
  have hOld (d : Fin v) (i : Fin t) : g9_native_t_labels0453 hR d i∈S := by
    apply hlim
    rw [show own (g9_native_t_labels0453 hR d i)=g9_native_t_donor0453 hc d from
      g9_native_t_labels_owner0453 hR hc d i]
    change u≤u+1+d.val
    omega
  have hSpecial (i : Fin s) : g9NativeSpecialLabel0945 hR i∈S := by
    apply hlim
    rw [show own (g9NativeSpecialLabel0945 hR i)=g9NativeSpecialReceiver0922 hc from
      (g9_native_special_stock_label0945 hR hc i).1]
    exact le_rfl
  have hMassT (d : Fin v) : mass (g9_native_t_donor0453 hc d)=
      ∑ i : Fin t,w (g9_native_t_labels0453 hR d i) :=
    g9_native_t_fibre_mass1034 hR hc ht S d (hOld d) part hRead chosen
  have hMassS : mass (g9NativeSpecialReceiver0922 hc)=
      ∑ i : Fin s,w (g9NativeSpecialLabel0945 hR i) :=
    g9_native_special_fibre_mass1207 hR hc S hSpecial part hRead chosen
  have hZero (p : Fin u) : mass (g9NativeSingletonReceiver0922 hc p)=0 := by
    let o := g9NativeSingletonReceiver0922 hc p
    let n := g8LiteralFibreLength0245 S.card part o
    let f := g8FibreOrder0134 (s:=S.card) part o
    have hNot (i : Fin n) : ¬ sel (f i).val.val := by
      rintro ⟨k,hk,hm⟩
      have hk' : k=(f i).val := Fin.ext hk
      subst k
      have hOwner : own (ord (f i).val).val=o := (hRead _).symm.trans (f i).property
      have hl := hDonors _ hm
      change u≤(own (ord (f i).val).val).val at hl
      rw [hOwner] at hl
      change u≤p.val at hl
      omega
    change g8OneWayStarMass0203 (List.ofFn (fun i : Fin n => @decide (sel (f i).val.val) (Classical.propDecidable _)))=0
    have hf : (fun i : Fin n => @decide (sel (f i).val.val) (Classical.propDecidable _))=(fun _ => false) := by
      funext i
      simp [hNot i]
    rw [hf]
    exact g9_ordinary_false_mass1207 n
  let e := g9NativeMarkEquiv0331 u s v t R hR
  have hZ (p : Fin u) : w (e (.inl p))=0 := by
    have hn : e (.inl p)∉chosen := by
      intro hp
      have h := hDonors _ hp
      change u≤(g9NativeOwner0331 hc (e.symm (e (.inl p)))).val at h
      rw [Equiv.symm_apply_apply] at h
      change u≤p.val at h
      omega
    exact if_neg hn
  let E : (Fin u ⊕ (Fin 1 ⊕ Fin v)) ≃ Fin c :=
    (Equiv.sumCongr (Equiv.refl (Fin u)) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  have hE0 (p : Fin u) : E (.inl p)=g9NativeSingletonReceiver0922 hc p := rfl
  have hE1 (z : Fin 1) : E (.inr (.inl z))=g9NativeSpecialReceiver0922 hc := by
    have hz : z=0 := Subsingleton.elim _ _
    subst z
    rfl
  have hE2 (d : Fin v) : E (.inr (.inr d))=g9_native_t_donor0453 hc d := by
    apply Fin.ext
    simp [E,g9_native_t_donor0453,Nat.add_assoc]
  have hM : (∑ p : Fin c,mass p) =
      (∑ i : Fin s,w (g9NativeSpecialLabel0945 hR i))+
      (∑ d : Fin v,∑ i : Fin t,w (g9_native_t_labels0453 hR d i)) := by
    rw [←Equiv.sum_comp E]
    simp [Fintype.sum_sum_type,hE0,hE1,hE2,hZero,hMassS,hMassT]
  have hW : (∑ i : Fin R,w i) =
      (∑ i : Fin s,w (g9NativeSpecialLabel0945 hR i))+
      (∑ d : Fin v,∑ i : Fin t,w (g9_native_t_labels0453 hR d i)) := by
    rw [←Equiv.sum_comp e,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [hZ,Finset.sum_const_zero,zero_add]
    rfl
  change (∑ p,mass p)=∑ i∈chosen,wt i
  rw [hM,←hW]
  unfold w
  rw [←Finset.sum_filter]
  simp

end
end RectangularH3.ThirdG9
