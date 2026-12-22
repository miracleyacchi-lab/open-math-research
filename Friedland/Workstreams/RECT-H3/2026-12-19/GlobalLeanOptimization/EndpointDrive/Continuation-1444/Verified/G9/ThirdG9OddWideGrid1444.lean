import ThirdG9OddPaidTrace1444
import ThirdG9OddJointMasks1444
import ThirdG9SpecialInOddBin1444
import ThirdG9OddNativePairLocal1352
import ThirdG9NativeSelectorTargets1034
import ThirdG9FullOwnerNativeBin0922
import ThirdG9OriginalGridReadback0857

namespace RectangularH3.ThirdG9
open MvPolynomial
open scoped BigOperators
noncomputable section

/-- On the wide odd demand branch with at least two complete ordinary
pairs, all Axis 3 bins are supplied by one native allocation. The
global standard consumer chooses a common original raw point. -/
theorem g9_odd_wide_grid1444 {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+v*t) (hc : c=u+1+v)
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2) (hv : (L-t+1)/2≤v)
    (ha : 2*t+1≤a) (hab : a≤b) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hOdd : ((t-1)*(L-t))%2=1) (hu : u%2=0) (hm : 2≤u/2) :
    GridSpan a b c R := by
  classical
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let recv := g9OddNativeReceiverBin0857 hc
  let P := g9NativeSpecialReceiver0922 hc
  let S := g9NativeSpecialRetained1057 hR hc
  let part := g9NativeSpecialPart1057 hR hc
  let ord := g9RestrictedChronological0453 key S
  let E := G9NativeOrderedEdges1034 own key
  let picks : E → G9WeightedPick2342 (fun i => Pi.single (own i) 1) (fun i => (key i).val) :=
    g9_native_weighted_pick1034 own key
  let l := fun e : E => (picks e).earlier
  let k := fun e : E => (picks e).later
  let rev := fun e : E => (picks e).reverse
  have hOld (d : Fin v) (i : Fin t) : g9_native_t_labels0453 hR d i∈S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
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
  obtain ⟨bin,reserve,seed,hSep,_,_,_,_,hUnion,hRes,left,right,hSplit⟩ :=
    g9_odd_paid_trace1444 hR hc ht hq hqt hFour hGap hCritical hOdd hu pay hPay hClean hMass
  let bridge (j : Fin (u/2)) := g9NativeWeightLabel0922 hR (by omega) (reserve j) 1
  obtain ⟨target,star,hTarget,hLeft,hRight,hBridge,hPaid⟩ :=
    g9_odd_joint_masks1444 hR hc (by omega) pay hPay bin left right bridge hSep hUnion
      (fun j => (hSplit j).1) (fun j => (hSplit j).2.2.1) (fun j => (hSplit j).2.2.2.1)
  have hRL : R=t+(a-t)*(b-t) := by
    have hL' : (L:ℤ)=(a:ℤ)+b-2 := by omega
    have htL : t≤L := by omega
    have hGap' : (R:ℤ)+(t:ℤ)*((L:ℤ)-t+1)=(a:ℤ)*b := by
      have h := congrArg (fun x : ℕ => (x:ℤ)) hGap
      push_cast [Nat.cast_sub htL] at h
      exact h
    have hh := g9_actual_special_budget0245 (a:ℤ) (b:ℤ) (L:ℤ) (t:ℤ) 0 (R:ℤ) hL' hGap'
    have hEq : (R:ℤ)-t=((a:ℤ)-t)*((b:ℤ)-t) := by simpa using hh
    have hhN : ((R-t:ℕ):ℤ)=(((a-t)*(b-t):ℕ):ℤ) := by
      push_cast [Nat.cast_sub htR,Nat.cast_sub (by omega : t≤a),
        Nat.cast_sub (by omega : t≤b)]
      exact hEq
    have hEqN : R-t=(a-t)*(b-t) := by exact_mod_cast hhN
    omega
  let D (x : Fin c) := g9LiteralBinReceivers0857 recv (recv x)
  let U (x : Fin c) := G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l (recv x)
  let sel (x : Fin c) : U x → G9Col0412 a b c R E := Subtype.val
  have hsel (x : Fin c) (y : U x) :
      g9LiteralColumnInside0412 (D x) own (g9LiteralMaskedExtra0857 target) l (sel x y) :=
    g9_literal_masked_bin_hsel0857 recv own star target hTarget l (recv x) y
  have hcov (x : Fin c) : ∃ y, x∈D y := ⟨x,by simp [D,g9LiteralBinReceivers0857]⟩
  have hlocal (x : Fin c) :
      ∃ raw : G9SameOriginalRaw0412 a b R → ℂ,
      Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
        l k rev (D x) (sel x)).map (eval raw)).mulVec := by
    by_cases hx : x.val < u
    · obtain ⟨j,hJ⟩ := g9_odd_axis_paired1444 hc hu x hx
      let A := g9OddPairAxis1300 (by omega : u<c) j false
      let B := g9OddPairAxis1300 (by omega : u<c) j true
      have hAB : recv A=recv B := (g9_odd_native_pair_axes1328 hc j).2.2.2
      have hX : recv x=recv A := by
        rcases hJ with hJ|hJ
        · exact congrArg recv hJ
        · exact (congrArg recv hJ).trans hAB.symm
      have hD : D x={A,B} := by
        change g9LiteralBinReceivers0857 recv (recv x)={A,B}
        rw [hX]
        exact g9_odd_pair_receivers1444 hc j
      have hL' : left j⊆bin j := by
        intro i hi
        apply Finset.mem_of_mem_erase (a:=bridge j)
        rw [←(hSplit j).2.2.2.1]
        exact Finset.mem_union.mpr (Or.inl hi)
      have hR' : right j⊆bin j := by
        intro i hi
        apply Finset.mem_of_mem_erase (a:=bridge j)
        rw [←(hSplit j).2.2.2.1]
        exact Finset.mem_union.mpr (Or.inr hi)
      have hPair := g9_odd_native_pair_local1352 (a:=a) (b:=b) hR hc (by omega) hm
        (by omega : t-q≤t) hL hFour ha hab (by omega) hGap hOdd pay bin reserve hPay hClean
        hSep (fun z => (hRes z).1) hUnion j (left j) (right j) hL' hR'
        (hSplit j).2.2.2.2.1 (hSplit j).2.2.2.2.2 target star hTarget
        (fun i hi => hLeft j i hi) (fun i hi => hRight j i hi) (hBridge j)
      dsimp only [sel,U]
      rw [hD,hX]
      exact hPair
    by_cases he : x=P
    · subst x
      have hRead (i : Fin S.card) (hi : g8_original_star_selector0245 part slot i.val) :
          target (ord i).val={P} :=
        (g9_native_selector_targets1034 hR hc (by omega) S hOld part hPart slot hNone _ hLegal
          target P hPaid i).mpr hi
      exact g9_special_in_odd_bin1444 hR hc (by omega : t-q≤a) (by omega : t-q≤b)
        hu star target hTarget slot hRead hOpen
    · have hupper := x.isLt
      have hx' : u<x.val := by
        by_contra hn
        apply he
        apply Fin.ext
        change x.val=u
        omega
      let d : Fin v := ⟨x.val-u-1,by omega⟩
      have he' : g9_native_t_donor0453 hc d=x := by
        apply Fin.ext
        change u+1+(x.val-u-1)=x.val
        omega
      have hLocal' := g9_full_owner_native_bin_hlocal0922 (a:=a) (b:=b) recv own star target
        l k rev (g9_native_t_donor0453 hc d) (g9_native_t_labels0453 hR d)
        (g9_odd_final_receivers1444 hc hu _ (by
          change u≤u+1+d.val
          omega))
        (g9_native_t_labels_owner0453 hR hc d) (by omega) (by omega) hRL
      rw [he'] at hLocal'
      exact hLocal'
  exact g9_grid_of_literal_original_locals0857 own (g9LiteralMaskedExtra0857 target)
    (fun i => (key i).val) picks D sel hsel hcov hlocal

end
end RectangularH3.ThirdG9
