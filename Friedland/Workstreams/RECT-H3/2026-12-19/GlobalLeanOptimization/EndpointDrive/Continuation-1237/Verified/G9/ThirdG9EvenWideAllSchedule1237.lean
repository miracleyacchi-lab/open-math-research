import ThirdG9EvenConcreteProvenance1237
import ThirdG9NativeOrdinaryPaidLocal1207
import ThirdG9NativeSelectorTargets1034
import ThirdG9NativeSpecialPhysicalLocal1057

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

/-- One Step A slot, and one actual Step B allocation on all original
marks. The full-owner and special local witnesses use the same target,
star function, physical labels, and both original ordered edges.
Ordinary bins use the identical assigned stock with donor provenance. -/
theorem g9_even_wide_all_schedule1237 {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (hv : (L-t+1)/2≤v)
    (ha : 2*t+1≤a) (hab : a≤b) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hEven : ((t-1)*(L-t))%2=0) :
    let own := g9NativePhysicalOwners0331 hR hc
    let key := g9NativeChronologicalKey0453 hR
    let E := G9NativeOrderedEdges1034 own key
    let l := fun e : E => (g9_native_weighted_pick1034 own key e).earlier
    let k := fun e : E => (g9_native_weighted_pick1034 own key e).later
    let rev := fun e : E => (g9_native_weighted_pick1034 own key e).reverse
    ∃ assigned : Fin u → Finset (Fin R),
    ∃ star : Fin R → Option (Fin c), ∃ target : Fin R → Finset (Fin c),
      (∀ i j, j∈target i → star i=some j ∧ own i≠j) ∧
      (∀ j, (∑ i∈assigned j,g9NativeTwoSizeWeight0945 hR hc i)=(t-1)*(L-t)/2) ∧
      (∀ j i, i∈assigned j ↔ target i={g9NativeSingletonReceiver0922 hc j}) ∧
      (∀ j (x : G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l j),
        g9LiteralColumnInside0412 (g9LiteralBinReceivers0857 id j) own
          (g9LiteralMaskedExtra0857 target) l x.val) ∧
      (∀ j : Fin c, ∃ p, j∈g9LiteralBinReceivers0857 id p) ∧
      (∀ j : Fin c,
        ∃ p : G9SameOriginalRaw0412 a b R → ℂ,
          Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
            l k rev (g9LiteralBinReceivers0857 id j)
            (Subtype.val : G9LiteralBinColumns0857 (a:=a) (b:=b) id own star l j →
              G9Col0412 a b c R E)).map (eval p)).mulVec) := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let P := g9NativeSpecialReceiver0922 hc
  let S := g9NativeSpecialRetained1057 hR hc
  let part := g9NativeSpecialPart1057 hR hc
  let ord := g9RestrictedChronological0453 key S
  let E := G9NativeOrderedEdges1034 own key
  let l := fun e : E => (g9_native_weighted_pick1034 own key e).earlier
  let k := fun e : E => (g9_native_weighted_pick1034 own key e).later
  let rev := fun e : E => (g9_native_weighted_pick1034 own key e).reverse
  have hOld (d : Fin v) (i : Fin t) : g9_native_t_labels0453 hR d i∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change g9NativePhysicalOwners0331 hR hc (g9_native_t_labels0453 hR d i) ≠ P
    rw [g9_native_t_labels_owner0453]
    intro h
    have hh := congrArg Fin.val h
    change u+1+d.val=u at hh
    omega
  have hPart (x : Fin S.card) : part x.val=own (ord x).val := by
    change (if hj : x.val<S.card then own (ord ⟨x.val,hj⟩).val else P)=_
    rw [dif_pos x.isLt]
  obtain ⟨slot,hPay,hClean,hMass,hNone,hLegal,hOpen⟩ :=
    g9_native_wide_special_raw_open1057 hR hc ht hq hqt hv ha hab htR hL hFour hGap
  let pay := fun d => (g8_original_star_shape0245 part slot (g9_native_t_donor0453 hc d)).degree
  obtain ⟨assigned,star,target,hStar,hTotal,hAssign,hDon,hPaid,hSel,hCover,hNative⟩ :=
    g9_even_concrete_native_provenance1237 hR hc (by omega) (by omega) (by omega) (by omega)
      htR hL hFour hGap hCritical hEven l k rev pay hPay none (fun d _ => hClean d) hMass
  refine ⟨assigned,star,target,hStar,hTotal,hAssign,hSel,hCover,?_⟩
  intro j
  by_cases hj : u≤j.val
  swap
  · let p : Fin u := ⟨j.val, by omega⟩
    have hEqJ : g9NativeSingletonReceiver0922 hc p=j := Fin.ext rfl
    have hEq : g9LiteralBinReceivers0857 id j={j} := by
      ext i
      simp [g9LiteralBinReceivers0857]
    rw [hEq,←hEqJ]
    exact g9_native_ordinary_paid_hlocal1207 hR hc (by omega) (by omega) ha hab hL
      (by omega) hGap hEven p star target (assigned p) (hDon p) (hTotal p)
      (fun i hi => (hAssign p i).mp hi) (fun i hi => (hStar i _ (by rw [hi]; simp)).1)
  by_cases hjP : j=P
  · subst j
    have hRead (i : Fin S.card) (hi : g8_original_star_selector0245 part slot i.val) :
        target (ord i).val={P} :=
      (g9_native_selector_targets1034 hR hc (by omega) S hOld part hPart slot hNone _ hLegal
        target P hPaid i).mpr hi
    have hSt (i) (hi : target i={P}) : star i=some P :=
      (hStar i P (by rw [hi]; exact Finset.mem_singleton_self P)).1
    have hLocal := g9_native_special_physical_hlocal1057 hR hc (by omega : t-q≤a)
      (by omega : t-q≤b) star target slot hRead hSt hOpen
    have hEq : g9LiteralBinReceivers0857 id P = {P} := by
      ext i
      simp [g9LiteralBinReceivers0857]
    rw [hEq]
    exact hLocal
  · have hupper := j.isLt
    have hj' : u<j.val := by
      by_contra h
      apply hjP
      apply Fin.ext
      change j.val=u
      omega
    let d : Fin v := ⟨j.val-u-1,by omega⟩
    have he : g9_native_t_donor0453 hc d=j := by
      apply Fin.ext
      change u+1+(j.val-u-1)=j.val
      omega
    have hNative' := hNative d
    dsimp only at hNative'
    rw [he] at hNative'
    exact hNative'

end
end RectangularH3.ThirdG9
