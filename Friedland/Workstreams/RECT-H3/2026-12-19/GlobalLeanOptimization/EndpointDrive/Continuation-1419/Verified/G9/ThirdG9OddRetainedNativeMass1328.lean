import ThirdG9OddRetainedMass1328
import ThirdG9OddIncomingDonorFree1300

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Exact mass of one actual ordinary side after deleting the two heads
and the literal incoming bridge's penultimate and terminal labels. -/
theorem g9_odd_retained_native_mass1328 {u s v t R c m : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 0<t) (hm : 2≤m)
    (pay : Fin v → ℕ) (bin : Fin m → Finset (Fin R)) (reserve : Fin m → Fin v)
    (hSep : Pairwise (fun j k => Disjoint (bin j) (bin k)))
    (hRes : ∀ i, g9NativeDonorStock0922 hR ht (reserve i) (pay (reserve i)) ⊆ bin i)
    (hUnion : ∀ i, bin i ⊆ g9DonorUnion0922
       (g9NativeSpecialStock0945 hR ::
          (List.finRange v).map (fun d => g9NativeDonorStock0922 hR ht d (pay d))))
    (j : Fin m) (P : Fin u) (β : Fin R)
    (hβ : (g9NativePhysicalOwners0331 hR hc β).val < u)
    (chosen : Finset (Fin R)) (hChosen : chosen⊆bin j) :
    let own := g9NativePhysicalOwners0331 hR hc
    let p := g9NativeSingletonReceiver0922 hc P
    let d := reserve (g9OddBridgeSource0857 j)
    let pen := g9NativeWeightLabel0922 hR ht d 1
    let last := g9NativeWeightLabel0922 hR ht d 0
    let S := (((Finset.univ.filter (fun x => own x≠p)).erase β).erase last).erase pen
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    let part := fun k : ℕ => if hk : k<S.card then own (ord ⟨k,hk⟩).val else g9NativeSpecialReceiver0922 hc
    let sel := fun k : ℕ => ∃ i : Fin S.card, i.val=k ∧ (ord i).val∈chosen
    (∑ o, g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel o)) =
      ∑ i∈chosen,g9NativeTwoSizeWeight0945 hR hc i := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let p := g9NativeSingletonReceiver0922 hc P
  let d := reserve (g9OddBridgeSource0857 j)
  let pen := g9NativeWeightLabel0922 hR ht d 1
  let last := g9NativeWeightLabel0922 hR ht d 0
  let S := (((Finset.univ.filter (fun x => own x≠p)).erase β).erase last).erase pen
  have hpen : own pen=g9_native_t_donor0453 hc d := g9_native_t_labels_owner0453 hR hc d _
  have hlast : own last=g9_native_t_donor0453 hc d := g9_native_t_labels_owner0453 hR hc d _
  have hTake (x : Fin R) (h : u≤(own x).val) (hh : own x≠g9_native_t_donor0453 hc d) : x∈S := by
    have hp : own x≠p := by
      intro he
      rw [he] at h
      change u≤P.val at h
      omega
    have hb : x≠β := by
      intro he
      subst x
      change u≤(own β).val at h
      change (own β).val<u at hβ
      omega
    have hi : x≠pen := fun he => hh ((congrArg own he).trans hpen)
    have hk : x≠last := fun he => hh ((congrArg own he).trans hlast)
    exact Finset.mem_erase.mpr ⟨hi,Finset.mem_erase.mpr ⟨hk,Finset.mem_erase.mpr
      ⟨hb,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩⟩⟩
  have hD (x : Fin R) (hx : x∈chosen) : u≤(own x).val := by
    obtain ⟨B,hB,hxB⟩ := (g9_mem_donor_union_iff0945 _ _).mp (hUnion _ (hChosen hx))
    rcases List.mem_cons.mp hB with hb|hb
    · subst B
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hxB
      change u≤(g9NativePhysicalOwners0331 hR hc (g9NativeSpecialLabel0945 hR l)).val
      rw [(g9_native_special_stock_label0945 hR hc l).1]
      exact le_rfl
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
      change u≤(g9NativePhysicalOwners0331 hR hc x).val
      rw [g9_native_stock_owner0945 hR hc ht e (pay e) x hxB]
      change u≤u+1+e.val
      omega
  have hO (x : Fin R) (hx : x∈chosen) : own x≠g9_native_t_donor0453 hc d :=
    g9_odd_incoming_donor_free1300 hR hc ht hm pay bin reserve hSep hRes hUnion j x (hChosen hx)
  have hAll (e : Fin v) (he : e≠d) (l : Fin t) : g9_native_t_labels0453 hR e l∈S := by
    apply hTake
    · change u≤(g9NativePhysicalOwners0331 hR hc (g9_native_t_labels0453 hR e l)).val
      rw [g9_native_t_labels_owner0453]
      change u≤u+1+e.val
      omega
    · change g9NativePhysicalOwners0331 hR hc (g9_native_t_labels0453 hR e l)≠_
      rw [g9_native_t_labels_owner0453]
      intro hh
      apply he
      apply Fin.ext
      have hn := congrArg Fin.val hh
      change u+1+e.val=u+1+d.val at hn
      omega
  have hSp (l : Fin s) : g9NativeSpecialLabel0945 hR l∈S := by
    apply hTake
    · change u≤(g9NativePhysicalOwners0331 hR hc (g9NativeSpecialLabel0945 hR l)).val
      rw [(g9_native_special_stock_label0945 hR hc l).1]
      exact le_rfl
    · change g9NativePhysicalOwners0331 hR hc (g9NativeSpecialLabel0945 hR l)≠_
      rw [(g9_native_special_stock_label0945 hR hc l).1]
      intro hh
      have hn := congrArg Fin.val hh
      change u=u+1+d.val at hn
      omega
  exact g9_odd_retained_mass1328 hR hc ht S chosen d hD hO hAll hSp

end
end RectangularH3.ThirdG9
