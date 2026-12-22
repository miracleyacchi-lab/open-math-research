import ThirdG9NormalizedSingletonWitness1328
import ThirdG9NormalizedNativeBin1034
import ThirdG9OddRetainedNativeMass1328
import ThirdG9OddOrdinaryTag1300
import ThirdG9NativeOrdinaryWidth1207

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- The normalized full row rank of either actual ordinary side of an
odd bin. The selected earlier labels are exactly its own half; the
other half and the incoming bridge retain their raw identities but are
not falsely counted as ordinary tests of this slice. -/
theorem g9_odd_ordinary_book_rank1328 {a b L u s v t R c m : ℕ}
    {I J : Type*} [Fintype I] [Fintype J]
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 4≤t) (hm : 2≤m) (hst : s≤t)
    (hL : L+2=a+b) (hFour : 4*t≤L) (ha : 2*t+1≤a) (hab : a≤b)
    (hRCount : 4≤R) (hGap : R+t*(L-t+1)=a*b)
    (hSize : (Fintype.card I=a-1 ∧ Fintype.card J=b-1) ∨
      (Fintype.card I=b-1 ∧ Fintype.card J=a-1))
    (hOdd : ((t-1)*(L-t))%2=1)
    (pay : Fin v → ℕ) (bin : Fin m → Finset (Fin R)) (reserve : Fin m → Fin v)
    (hSep : Pairwise (fun j k => Disjoint (bin j) (bin k)))
    (hRes : ∀ i, g9NativeDonorStock0922 hR (by omega) (reserve i) (pay (reserve i)) ⊆ bin i)
    (hUnion : ∀ i, bin i ⊆ g9DonorUnion0922
       (g9NativeSpecialStock0945 hR ::
          (List.finRange v).map (fun d => g9NativeDonorStock0922 hR (by omega) d (pay d))))
    (j : Fin m) (P : Fin u) (β : Fin R)
    (hβ : (g9NativePhysicalOwners0331 hR hc β).val < u)
    (hβP : g9NativePhysicalOwners0331 hR hc β ≠ g9NativeSingletonReceiver0922 hc P)
    (flip : Bool) (chosen : Finset (Fin R)) (hChosen : chosen⊆bin j)
    (hWeight : (∑ i∈chosen,g9NativeTwoSizeWeight0945 hR hc i)=(t-1)*(L-t)/2) :
    let own := g9NativePhysicalOwners0331 hR hc
    let p := g9NativeSingletonReceiver0922 hc P
    let d := reserve (g9OddBridgeSource0857 j)
    let pen := g9NativeWeightLabel0922 hR (by omega) d 1
    let last := g9NativeWeightLabel0922 hR (by omega) d 0
    let S := (((Finset.univ.filter (fun x => own x≠p)).erase β).erase last).erase pen
    let key := g9NativeChronologicalKey0453 hR
    let pick := fun i : Fin R => if i∈chosen then some p else none
    let E := G9NormalizedNativeBin1034 own key S pick p
    let l : E → Fin S.card := g9NormalizedNativeL1034
    let k : E → Fin S.card := g9NormalizedNativeK1034
    let rev : E → Bool := fun e => if flip then !e.val.2 else e.val.2
    ∃ raw, Function.Surjective ((g9NormalizedFamily0945 (I:=I) (J:=J) l k rev).map
      (eval raw)).mulVec := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let p := g9NativeSingletonReceiver0922 hc P
  let d := reserve (g9OddBridgeSource0857 j)
  let pen := g9NativeWeightLabel0922 hR (by omega) d 1
  let last := g9NativeWeightLabel0922 hR (by omega) d 0
  let S := (((Finset.univ.filter (fun x => own x≠p)).erase β).erase last).erase pen
  let key := g9NativeChronologicalKey0453 hR
  let ord := g9RestrictedChronological0453 key S
  let part := fun k : ℕ => if hk : k<S.card then own (ord ⟨k,hk⟩).val else g9NativeSpecialReceiver0922 hc
  let sel := fun k : ℕ => ∃ i : Fin S.card, i.val=k ∧ (ord i).val∈chosen
  let pick := fun i : Fin R => if i∈chosen then some p else none
  have hRead (i : Fin S.card) : part i.val=own (ord i).val := by simp [part,i.isLt]
  have hSel (i : Fin S.card) (hi : sel i.val) : pick (ord i).val=some p := by
    obtain ⟨k,hk,hh⟩ := hi
    have hki : k=i := Fin.ext hk
    subst k
    simp [pick,hh]
  have hpen : own pen=g9_native_t_donor0453 hc d := g9_native_t_labels_owner0453 hR hc d _
  have hlast : own last=g9_native_t_donor0453 hc d := g9_native_t_labels_owner0453 hR hc d _
  have hDon (x : Fin R) (hx : own x=g9_native_t_donor0453 hc d) : (own x).val=u+1+d.val :=
    congrArg Fin.val hx
  have hDiff (x : Fin R) (hx : own x=g9_native_t_donor0453 hc d) : x≠β ∧ own x≠p := by
    have hx' := hDon x hx
    constructor
    · intro he
      subst x
      change (own β).val<u at hβ
      omega
    · intro he
      rw [he] at hx'
      change P.val=u+1+d.val at hx'
      omega
  have hlp : last≠pen := by
    intro he
    have hh := congrArg (g9NativePhysicalOrder0331 hR) he
    change g9NativePhysicalOrder0331 hR (g9_native_t_labels0453 hR d ⟨t-1-0,by omega⟩) =
      g9NativePhysicalOrder0331 hR (g9_native_t_labels0453 hR d ⟨t-1-1,by omega⟩) at hh
    rw [g9_native_t_labels_order0453,g9_native_t_labels_order0453] at hh
    simp only at hh
    omega
  obtain ⟨_,_,_,_,_,_,hCard⟩ := g9_odd_ordinary_tag1300 hR hc P β last pen
    (hDiff last hlast).1.symm (hDiff pen hpen).1.symm hlp hβP
    (hDiff last hlast).2 (hDiff pen hpen).2
  have hMass0 := g9_odd_retained_native_mass1328 hR hc (by omega) hm
    pay bin reserve hSep hRes hUnion j P β hβ chosen hChosen
  have hMass : 2*(∑ o,g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel o))=
      (t-1)*(L-t)-1 := by
    change (∑ o,g8OneWayStarMass0203 (g8ActualFibreSelections0134 (s:=S.card) part sel o)) = _ at hMass0
    rw [hMass0,hWeight]
    omega
  have hWidth (o : Fin c) :=
    g9_native_ordinary_width1207 hR hc hst (by omega) S part hRead sel o
  let E := G9NormalizedNativeBin1034 own key S pick p
  let l : E → Fin S.card := g9NormalizedNativeL1034
  let k : E → Fin S.card := g9NormalizedNativeK1034
  let rev : E → Bool := fun e => if flip then !e.val.2 else e.val.2
  have hEdges0 := g9_normalized_native_bin_hEdges1034 own key S pick p part sel hRead hSel
  have hEdges : ∀ i j : Fin S.card, i<j → sel i.val → part i.val=part j.val →
      (∃ e, (if rev e then (k e,l e) else (l e,k e))=(i,j)) ∧
      (∃ e, (if rev e then (k e,l e) else (l e,k e))=(j,i)) := by
    intro x y hxy hx ho
    obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩ := hEdges0 x y hxy hx ho
    cases hf' : flip
    · exact ⟨⟨e,by simpa [rev,hf'] using he⟩,⟨f,by simpa [rev,hf'] using hf⟩⟩
    · have hflip (e : E) :
          (if rev e then (k e,l e) else (l e,k e))=
            Prod.swap (if e.val.2 then (k e,l e) else (l e,k e)) := by
        cases he' : e.val.2 <;> simp [rev,hf',he']
      exact ⟨⟨f,(hflip f).trans (congrArg Prod.swap hf)⟩,
        ⟨e,(hflip e).trans (congrArg Prod.swap he)⟩⟩
  exact g9_normalized_singleton_rank1328 l k rev part sel hEdges a b L t R hL hFour ha hab ht
    hRCount hGap hSize hCard hWidth hMass

end
end RectangularH3.ThirdG9
