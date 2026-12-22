import ThirdG9NativeFibreMass1034
import ThirdG9SpecialFibreMass1207

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

private theorem g9_mixed_false_mass1616 (n : ℕ) :
    g8OneWayStarMass0203 (List.ofFn (fun _ : Fin n => false))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ]; simpa [g8OneWayStarMass0203] using ih

/-- Mixed ordinary Q: the removed special head does not change any
charged edge. The actual mixed ordinary half has no selected special
mark and no selected incoming-donor mark. -/
theorem g9_mixed_ordinary_retained_mass1616 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 0<t)
    (S chosen : Finset (Fin R)) (omitted : Fin v)
    (hDonors : ∀ x∈chosen, u≤(g9NativePhysicalOwners0331 hR hc x).val)
    (hOmit : ∀ x∈chosen, g9NativePhysicalOwners0331 hR hc x≠g9_native_t_donor0453 hc omitted)
    (hT : ∀ (d : Fin v), d≠omitted → ∀ i, g9_native_t_labels0453 hR d i∈S)
    (hNoSpecial : ∀ x∈chosen, g9NativePhysicalOwners0331 hR hc x≠g9NativeSpecialReceiver0922 hc) :
    let own := g9NativePhysicalOwners0331 hR hc
    let key := g9NativeChronologicalKey0453 hR
    let P := g9NativeSpecialReceiver0922 hc
    let ord := g9RestrictedChronological0453 key S
    let part := fun k : ℕ => if hk : k<S.card then own (ord ⟨k,hk⟩).val else P
    let sel := fun k : ℕ => ∃ i : Fin S.card, i.val=k ∧ (ord i).val∈chosen
    (∑ p, g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel p)) =
      ∑ x∈chosen,g9NativeTwoSizeWeight0945 hR hc x := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let P := g9NativeSpecialReceiver0922 hc
  let ord := g9RestrictedChronological0453 key S
  let part := fun k : ℕ => if hk : k<S.card then own (ord ⟨k,hk⟩).val else P
  let sel := fun k : ℕ => ∃ i : Fin S.card, i.val=k ∧ (ord i).val∈chosen
  let mass := fun p => g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel p)
  let wt := g9NativeTwoSizeWeight0945 hR hc
  let w := fun i : Fin R => if i∈chosen then wt i else 0
  have hRead (i : Fin S.card) : part i.val=own (ord i).val := by
    simp [part,i.isLt]
  have hFalse (o : Fin c) (hNot : ∀ x∈chosen, own x≠o) : mass o=0 := by
    let n := g8LiteralFibreLength0245 S.card part o
    let f := g8FibreOrder0134 (s:=S.card) part o
    have he (i : Fin n) : ¬ sel (f i).val.val := by
      rintro ⟨k,hk,hm⟩
      have hk' : k=(f i).val := Fin.ext hk
      subst k
      have hOwner : own (ord (f i).val).val=o := (hRead _).symm.trans (f i).property
      exact hNot _ hm hOwner
    unfold mass g8ActualFibreSelections0134
    calc
      _ = g8OneWayStarMass0203 (List.ofFn (fun _ : Fin n => false)) := by
        apply congrArg g8OneWayStarMass0203
        apply congrArg List.ofFn
        funext i
        simp
        exact he i
      _ = 0 := g9_mixed_false_mass1616 n
  have hMassT (d : Fin v) : mass (g9_native_t_donor0453 hc d)=
      ∑ i : Fin t,w (g9_native_t_labels0453 hR d i) := by
    by_cases h : d=omitted
    · subst d
      rw [hFalse _ hOmit]
      symm
      apply Finset.sum_eq_zero
      intro i _
      apply if_neg
      intro hi
      exact hOmit _ hi (g9_native_t_labels_owner0453 hR hc omitted i)
    · exact g9_native_t_fibre_mass1034 hR hc ht S d (hT d h) part hRead chosen
  have hMassS : mass (g9NativeSpecialReceiver0922 hc)=
      ∑ i : Fin s,w (g9NativeSpecialLabel0945 hR i) :=
    by
      rw [hFalse _ hNoSpecial]
      symm
      apply Finset.sum_eq_zero
      intro j _
      apply if_neg
      intro hj
      exact hNoSpecial _ hj (g9_native_special_stock_label0945 hR hc j).1
  have hZero (p : Fin u) : mass (g9NativeSingletonReceiver0922 hc p)=0 := by
    apply hFalse
    intro x hx he
    have h := hDonors x hx
    change u≤(own x).val at h
    rw [he] at h
    change u≤p.val at h
    omega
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
