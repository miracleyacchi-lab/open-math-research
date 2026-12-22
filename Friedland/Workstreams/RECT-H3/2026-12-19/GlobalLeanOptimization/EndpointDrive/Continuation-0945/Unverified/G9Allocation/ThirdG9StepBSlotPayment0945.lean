import ThirdG9StepBChronologicalRead0945
import ThirdG9StepBPaidStock0945

namespace RectangularH3.ThirdG9
noncomputable section

/-- The actual Step A selected G8 center, transported by the same retained
order back into Fin R, is the label deleted by Step B for its degree.
The equality is on labels, not only on their weight. -/
theorem g9_native_paid_slot_erases_center0945 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 0<t) (d : Fin v)
    (S : Finset (Fin R)) (hOld : ∀ j, g9_native_t_labels0453 hR d j∈S)
    (part : ℕ → Fin c)
    (hRead : ∀ x : Fin S.card, part x.val=
      g9NativePhysicalOwners0331 hR hc
        (g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S x).val)
    (slot : G8OriginalStarPlacement0245 S.card part)
    (i : Fin (g8LiteralFibreLength0245 S.card part (g9_native_t_donor0453 hc d)))
    (hi : slot (g9_native_t_donor0453 hc d)=some i) (hp : i.val+1<t) :
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    let p := g9_native_t_donor0453 hc d
    let center := (ord ((g8FibreOrder0134 (s:=S.card) part p) i).val).val
    let k := (g8_original_star_shape0245 part slot p).degree
    g8_original_star_selector0245 part slot ((g8FibreOrder0134 (s:=S.card) part p) i).val.val ∧
    g9NativeOriginalWeight0922 hR center=k ∧
    g9NativeDonorStock0922 hR ht d k=(g9NativeDonorStock0922 hR ht d 0).erase center := by
  classical
  dsimp only
  let p := g9_native_t_donor0453 hc d
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  let center := (ord ((g8FibreOrder0134 (s:=S.card) part p) i).val).val
  let k := (g8_original_star_shape0245 part slot p).degree
  change _ ∧ g9NativeOriginalWeight0922 hR center=k ∧ _
  obtain ⟨hCard,hF⟩ := g9_native_t_fibre_read0945 hR hc d S hOld part hRead
  let j := Fin.cast hCard.symm i
  have hcast : Fin.cast hCard j=i := by apply Fin.ext; rfl
  have he : center=g9_native_t_labels0453 hR d j := by
    have h := hF j
    change (ord ((g8FibreOrder0134 (s:=S.card) part p) (Fin.cast hCard j)).val).val = g9_native_t_labels0453 hR d j at h
    simpa only [hcast] using h
  have hk : k=t-1-i.val := by
    have hpi : slot p=some i := hi
    have hCard' : t=g8LiteralFibreLength0245 S.card part p := hCard
    simp only [k,g8_original_star_shape0245,hpi,G8SingleStarFibre0245.degree]
    omega
  have hlabel : g9NativeWeightLabel0922 hR ht d k=center := by
    rw [he]
    unfold g9NativeWeightLabel0922
    congr 1
    apply Fin.ext
    change t-1-k=i.val
    omega
  have hk0 : 0<k := by omega
  have hkt : k<t := by omega
  refine ⟨(g8_original_star_selector_iff0245 part slot p i).mpr hi,?_,?_⟩
  · rw [←hlabel]
    exact g9_native_weight_read0922 hR ht d hkt
  · change g9NativeDonorStock0922 hR ht d k=(g9NativeDonorStock0922 hR ht d 0).erase center
    rw [←hlabel]
    exact (g9_native_paid_stock_erase0945 hR ht d k hk0 hkt).1

end
end RectangularH3.ThirdG9
