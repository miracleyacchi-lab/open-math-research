import ThirdG9MixedFloorReadback1521
import ThirdG9StepBSlotPayment0945
import ThirdG9NativeSpecialHeadTag1057

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- One native floor book, excluding the logical donor of the incoming
bridge before any payment. Its selected columns are the literal paid
marks, and its exact degree ledger pays the subsequent stock cut. -/
theorem g9_mixed_special_native_book1616 {u v t q R c L : ℕ}
    (hR : R=u+(t-q)+(v+1)*t) (hc : c=u+1+(v+1)) (ht : 6≤t)
    (hL : 4*t≤L) (hq : 1≤q) (hqt : q≤t-2)
    (hv : (L-t+1)/2≤v) (hOdd : q*(L-2*t+q+1)%2=1)
    (d₀ : Fin (v+1)) (p : Fin u) :
    let own := g9NativePhysicalOwners0331 hR hc
    let P := g9NativeSpecialReceiver0922 hc
    let β := g9NativeMarkEquiv0331 u (t-q) (v+1) t R hR (.inl p)
    let i := g9NativeWeightLabel0922 hR (by omega) d₀ 1
    let k := g9NativeWeightLabel0922 hR (by omega) d₀ 0
    let U := (((Finset.univ.filter (fun x => own x≠P)).erase β).erase k).erase i
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) U
    let part := fun j : ℕ => if hj : j<U.card then own (ord ⟨j,hj⟩).val else P
    ∃ slot : G8OriginalStarPlacement0245 U.card part,
      let shape := g8_original_star_shape0245 part slot
      let pay := fun d => (shape (g9_native_t_donor0453 hc d)).degree
      (∀ d, pay d<t) ∧ (∀ d, pay d=0 ∨ 3≤pay d) ∧ pay d₀=0 ∧
      (∑ d,pay d)=q*(L-2*t+q+1)/2 ∧
      2*(∑ z,(shape z).degree)=q*(L-2*t+q+1)-1 ∧
      (∀ z, g8ActualFibreSelections0134 (s:=U.card) part (g8_original_star_selector0245 part slot) z=(shape z).flags) ∧
      (∀ z, (shape z).legal (max 3 q+1)) ∧
      (∀ j : Fin U.card, g8_original_star_selector0245 part slot j.val →
        ∃ d : Fin (v+1), d≠d₀ ∧ 0<pay d ∧
        (ord j).val=g9NativeWeightLabel0922 hR (by omega) d (pay d)) := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let P := g9NativeSpecialReceiver0922 hc
  let mark := g9NativeMarkEquiv0331 u (t-q) (v+1) t R hR
  let β := mark (.inl p)
  let i := g9NativeWeightLabel0922 hR (by omega) d₀ 1
  let k := g9NativeWeightLabel0922 hR (by omega) d₀ 0
  let U := (((Finset.univ.filter (fun x => own x≠P)).erase β).erase k).erase i
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) U
  let part := fun j : ℕ => if hj : j<U.card then own (ord ⟨j,hj⟩).val else P
  let T := g9_native_t_donor0453 hc
  let donor := d₀.succAboveEmb.trans T
  have hP : (P : Fin c).val=u := rfl
  have hβ : (own β).val=p.val := by
    change (g9NativeOwner0331 hc (mark.symm (mark (.inl p)))).val=p.val
    rw [Equiv.symm_apply_apply]
    rfl
  have hi : own i=T d₀ := g9_native_t_labels_owner0453 hR hc d₀ _
  have hk : own k=T d₀ := g9_native_t_labels_owner0453 hR hc d₀ _
  have hRead (j : Fin U.card) : part j.val=own (ord j).val := by simp [part,j.isLt]
  have hOld (d : Fin (v+1)) (hd : d≠d₀) (n : Fin t) :
      g9_native_t_labels0453 hR d n∈U := by
    let x := g9_native_t_labels0453 hR d n
    have hOwn : own x=T d := g9_native_t_labels_owner0453 hR hc d n
    have hBig : (own x).val=u+1+d.val := congrArg Fin.val hOwn
    have hi' : x≠i := fun h => hd (T.injective (hOwn.symm.trans ((congrArg own h).trans hi)))
    have hk' : x≠k := fun h => hd (T.injective (hOwn.symm.trans ((congrArg own h).trans hk)))
    have hb' : x≠β := by intro h; rw [h,hβ] at hBig; omega
    have hp' : own x≠P := by intro h; rw [h,hP] at hBig; omega
    exact Finset.mem_erase.mpr ⟨hi',Finset.mem_erase.mpr ⟨hk',Finset.mem_erase.mpr
      ⟨hb',Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'⟩⟩⟩⟩
  have hWidth (d : Fin (v+1)) (hd : d≠d₀) :
      t=g8LiteralFibreLength0245 U.card part (T d) :=
    (g9_native_t_fibre_read0945 hR hc d U (hOld d hd) part hRead).choose
  obtain ⟨slot,hNone,hShapes,hLegal,hMass⟩ := g9_mixed_floor_paid_readback1521 part t L q v donor
    (fun d => by
      change t≤g8LiteralFibreLength0245 U.card part (T (d₀.succAbove d))
      exact le_of_eq (hWidth _ (Fin.succAbove_ne d₀ d))) ht hL hq hqt hv hOdd
  let shape := g8_original_star_shape0245 part slot
  let pay := fun d => (shape (T d)).degree
  have hZero : slot (T d₀)=none := by
    apply hNone
    rintro ⟨x,hx⟩
    exact Fin.succAbove_ne d₀ x (T.injective hx)
  have hPaid0 : pay d₀=0 := by simp [pay,shape,g8_original_star_shape0245,hZero,G8SingleStarFibre0245.degree]
  have hPayout (d : Fin (v+1)) : pay d<t ∧ (pay d=0 ∨ 3≤pay d) := by
    by_cases hd : d=d₀
    · subst d
      rw [hPaid0]
      exact ⟨by omega,Or.inl rfl⟩
    cases hsl : slot (T d) with
    | none => simp [pay,shape,g8_original_star_shape0245,hsl,G8SingleStarFibre0245.degree,show 0<t by omega]
    | some j =>
      have hLeg := hLegal (T d)
      rw [g8_original_star_shape0245,hsl] at hLeg
      change 3≤g8LiteralFibreLength0245 U.card part (T d)-j.val-1 ∧ _ at hLeg
      have hw := hWidth d hd
      change (g8_original_star_shape0245 part slot (T d)).degree<t ∧
        ((g8_original_star_shape0245 part slot (T d)).degree=0 ∨
          3≤(g8_original_star_shape0245 part slot (T d)).degree)
      rw [g8_original_star_shape0245,hsl]
      simp only [G8SingleStarFibre0245.degree]
      omega
  have hImg : (∑ z : Fin c,(shape z).degree)=∑ z∈Finset.univ.image T,(shape z).degree := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have hN : slot z=none := hNone z (by
      rintro ⟨d,hd⟩
      apply hz
      exact Finset.mem_image.mpr ⟨d₀.succAbove d,Finset.mem_univ _,hd⟩)
    simp [shape,g8_original_star_shape0245,hN,G8SingleStarFibre0245.degree]
  rw [Finset.sum_image (fun i _ j _ hh => T.injective hh)] at hImg
  have hSum : (∑ d,pay d)=q*(L-2*t+q+1)/2 := by
    change 2*(∑ z,(shape z).degree)=_ at hMass
    rw [hImg] at hMass
    change 2*(∑ d,pay d)=_ at hMass
    omega
  refine ⟨slot,fun _ => (hPayout _).1,fun _ => (hPayout _).2,hPaid0,hSum,hMass,hShapes,hLegal,?_⟩
  intro j hj
  obtain ⟨z,n,hn,he⟩ := hj
  have hE : ∃ d, donor d=z := by
    by_contra ha
    rw [hNone z ha] at hn
    contradiction
  obtain ⟨d,hd⟩ := hE
  subst z
  let e := d₀.succAbove d
  have hne : e≠d₀ := Fin.succAbove_ne d₀ d
  have hw := hWidth e hne
  have hLeg := hLegal (T e)
  change slot (T e)=some n at hn
  rw [g8_original_star_shape0245,hn] at hLeg
  change 3≤g8LiteralFibreLength0245 U.card part (T e)-n.val-1 ∧ _ at hLeg
  have hj0 : ((g8FibreOrder0134 (s:=U.card) part (T e)) n).val=j := Fin.ext he
  have hdeg : pay e=t-n.val-1 := by
    change (g8_original_star_shape0245 part slot (T e)).degree=_
    rw [g8_original_star_shape0245,hn]
    change g8LiteralFibreLength0245 U.card part (T e)-n.val-1=_
    omega
  refine ⟨e,hne,?_,?_⟩
  · change 0<pay e
    omega
  · change (ord j).val=g9NativeWeightLabel0922 hR (by omega) e (pay e)
    rw [hdeg]
    obtain ⟨hCard,hF⟩ := g9_native_t_fibre_read0945 hR hc e U (hOld e hne) part hRead
    let jn : Fin t := Fin.cast hCard.symm n
    have hcst : Fin.cast hCard jn=n := by apply Fin.ext; rfl
    have hAt := hF jn
    change (ord ((g8FibreOrder0134 (s:=U.card) part (T e))
      (Fin.cast hCard jn)).val).val=g9_native_t_labels0453 hR e jn at hAt
    let label := fun x : Fin (g8LiteralFibreLength0245 U.card part (T e)) =>
      (ord ((g8FibreOrder0134 (s:=U.card) part (T e)) x).val).val
    have hAt' : label n=g9_native_t_labels0453 hR e jn :=
      (congrArg label hcst).symm.trans hAt
    have hOrd : label n=(ord j).val := congrArg (fun j' => (ord j').val) hj0
    rw [←hOrd,hAt']
    unfold g9NativeWeightLabel0922
    congr 1
    apply Fin.ext
    change n.val=t-1-(t-n.val-1)
    omega

end
end RectangularH3.ThirdG9
