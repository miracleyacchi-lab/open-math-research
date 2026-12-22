import ThirdG9StepBChronologicalRead0945
import ThirdG9StepBSpecialStock0945

namespace RectangularH3.ThirdG9
noncomputable section

private theorem g9_special_label_of_owner1207 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (x : Fin R)
    (hx : g9NativePhysicalOwners0331 hR hc x=g9NativeSpecialReceiver0922 hc) :
    ∃ j : Fin s, g9NativeSpecialLabel0945 hR j=x := by
  let e := g9NativeMarkEquiv0331 u s v t R hR
  obtain ⟨z,rfl⟩ := e.surjective x
  rcases z with i|i|⟨i,j⟩
  · have he := congrArg Fin.val hx
    simp only [e,g9NativePhysicalOwners0331,Function.comp_apply,Equiv.symm_apply_apply,
      g9NativeOwner0331,g9NativeSpecialReceiver0922] at he
    change i.val=u at he
    omega
  · exact ⟨i,rfl⟩
  · have he := congrArg Fin.val hx
    simp only [e,g9NativePhysicalOwners0331,Function.comp_apply,Equiv.symm_apply_apply,
      g9NativeOwner0331,g9NativeSpecialReceiver0922] at he
    change u+1+i.val=u at he
    omega

private theorem g9_special_chronological_key1207 {u s v t R : ℕ}
    (hR : R=u+s+v*t) (i : Fin s) :
    (g9NativeChronologicalKey0453 hR (g9NativeSpecialLabel0945 hR i)).val=u+i.val := by
  simp only [g9NativeSpecialLabel0945,g9NativeChronologicalKey0453,Equiv.trans_apply,
    Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr,Sum.map_inl,
    finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,
    finCongr_apply,Fin.val_cast,Fin.val_natAdd]
  rfl

/-- The ordinary receiver retains the original special donor's entire
ordered fibre, so its mass is read with weight s-1-j, not t-1-j. -/
theorem g9_native_special_fibre_read1207 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v)
    (S : Finset (Fin R)) (hOld : ∀ j, g9NativeSpecialLabel0945 hR j∈S)
    (part : ℕ → Fin c)
    (hRead : ∀ x : Fin S.card, part x.val=
      g9NativePhysicalOwners0331 hR hc
        (g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S x).val) :
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    let p := g9NativeSpecialReceiver0922 hc
    ∃ h : s=g8LiteralFibreLength0245 S.card part p,
      ∀ j : Fin s,
        (ord ((g8FibreOrder0134 (s:=S.card) part p) (Fin.cast h j)).val).val =
          g9NativeSpecialLabel0945 hR j := by
  classical
  dsimp only
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  let p := g9NativeSpecialReceiver0922 hc
  let old := g9NativeSpecialLabel0945 hR
  let l (j : Fin s) : S := ⟨old j,hOld j⟩
  let f (j : Fin s) : {x : Fin S.card // part x.val=p} :=
    ⟨ord.symm (l j),by
      rw [hRead]
      change g9NativePhysicalOwners0331 hR hc (ord (ord.symm (l j))).val=p
      rw [Equiv.apply_symm_apply]
      exact (g9_native_special_stock_label0945 hR hc j).1⟩
  have hf : Function.Surjective f := by
    intro x
    have hx := x.property
    rw [hRead] at hx
    obtain ⟨j,hj⟩ := g9_special_label_of_owner1207 hR hc (ord x.val).val hx
    refine ⟨j,Subtype.ext ?_⟩
    apply ord.injective
    change ord (ord.symm (l j)) = ord x.val
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hj
  have hMono : StrictMono f := by
    intro i j hij
    change (f i).val < (f j).val
    by_contra! h
    have hm := (g9_restricted_chronological_key_strict0453
      (g9NativeChronologicalKey0453 hR) S).monotone h
    change (g9NativeChronologicalKey0453 hR (ord (ord.symm (l j))).val).val ≤
      (g9NativeChronologicalKey0453 hR (ord (ord.symm (l i))).val).val at hm
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hm
    change (g9NativeChronologicalKey0453 hR (old j)).val ≤
      (g9NativeChronologicalKey0453 hR (old i)).val at hm
    rw [g9_special_chronological_key1207,g9_special_chronological_key1207] at hm
    have hi : i.val<j.val := hij
    omega
  let E := hMono.orderIsoOfSurjective f hf
  let : Fintype {x : Fin S.card // part x.val=p} :=
    @Subtype.fintype (Fin S.card) (fun x => part x.val=p) (fun _ => Classical.propDecidable _) _
  have hCard : s=g8LiteralFibreLength0245 S.card part p := by
    have h := Fintype.card_congr E.toEquiv
    rw [Fintype.card_fin] at h
    exact h
  let ec : Fin s ≃o Fin (g8LiteralFibreLength0245 S.card part p) :=
    Fin.castOrderIso hCard
  have hEq : ec.trans (g8FibreOrder0134 (s:=S.card) part p) = E := Subsingleton.elim _ _
  refine ⟨hCard,?_⟩
  intro j
  have hj := congrArg (fun e : Fin s ≃o {x : Fin S.card // part x.val=p} => e j) hEq
  have hj' : (g8FibreOrder0134 (s:=S.card) part p) (Fin.cast hCard j)=f j := hj
  rw [hj']
  change (ord (ord.symm (l j))).val=_
  rw [Equiv.apply_symm_apply]

end
end RectangularH3.ThirdG9
