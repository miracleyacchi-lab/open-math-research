import ThirdG9OddPaidTrace1444
import G9EvenFullRosterGrid0615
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

/-- On the full-roster wide odd demand branch with at least two complete ordinary
pairs, all Axis 3 bins are supplied by one native allocation. The
global standard consumer chooses a common original raw point. -/
theorem g9_odd_full_roster_grid0615 {a b c R u v t L : ℕ}
    (hR : R=u+t+v*t) (hc : c=u+1+v)
    (ht : 6≤t)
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
  let E := G9NativeOrderedEdges1034 own key
  let picks : E → G9WeightedPick2342 (fun i => Pi.single (own i) 1) (fun i => (key i).val) :=
    g9_native_weighted_pick1034 own key
  let l := fun e : E => (picks e).earlier
  let k := fun e : E => (picks e).later
  let rev := fun e : E => (picks e).reverse
  let pay : Fin v → ℕ := fun _ => 0
  have hPay : ∀ d, pay d<t := fun _ => by dsimp [pay]; omega
  have hClean : ∀ d, pay d=0 ∨ 3≤pay d := fun _ => Or.inl rfl
  have hR0 : R=u+(t-0)+v*t := by simpa using hR
  have hTotal := g9_odd_normal_total_capacity1034 (q:=0) (by omega : 2≤t)
    (Nat.zero_le t) hFour hR0 hc hGap hCritical hOdd hu
  have hTotal' : (u/2)*((t-1)*(L-t)/2+(t-1)*(L-t)/2+1)≤
      v*(t*(t-1)/2)+t*(t-1)/2 := by simpa using hTotal
  let T := t*(t-1)/2
  let D := (t-1)*(L-t)
  let H := D/2
  have hT : 2*T=t*(t-1) := by
    dsimp [T]
    rw [←Finset.sum_range_id,←Finset.sum_range_id_mul_two t,Nat.mul_comm]
  have hRoom : 3*(t*(t-1))≤D := by
    dsimp [D]
    rw [←Nat.mul_assoc,Nat.mul_comm (t-1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hBin : 5*T≤H+H+1 := by
    change D%2=1 at hOdd
    dsimp [H]
    omega
  obtain ⟨bin,reserve,seed,hSep,_,_,_,_,hUnion,hRes,left,right,hSplit⟩ :=
    g9_odd_native_trace1012 (m:=u/2) hR hc (by omega) (by omega) (by omega)
      pay hPay hClean hBin (by simpa [H,D,pay] using hTotal')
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
        (by omega : t≤t) hL hFour ha hab (by omega) hGap hOdd pay bin reserve hPay hClean
        hSep (fun z => (hRes z).1) hUnion j (left j) (right j) hL' hR'
        (hSplit j).2.2.2.2.1 (hSplit j).2.2.2.2.2 target star hTarget
        (fun i hi => hLeft j i hi) (fun i hi => hRight j i hi) (hBridge j)
      dsimp only [sel,U]
      rw [hD,hX]
      exact hPair
    by_cases he : x=P
    · subst x
      let sp : Fin t ↪ Fin R :=
        ⟨g9NativeSpecialLabel0945 hR, by
          intro x y he
          unfold g9NativeSpecialLabel0945 at he
          exact Sum.inl.inj (Sum.inr.inj ((g9NativeMarkEquiv0331 u t v t R hR).injective he))⟩
      have hOwn : ∀ i, own (sp i)=P := fun i => (g9_native_special_stock_label0945 hR hc i).1
      exact g9_full_owner_native_bin_hlocal0922 (a:=a) (b:=b) recv own star target
        l k rev P sp (g9_odd_final_receivers1444 hc hu P (by
          change u≤u
          omega)) hOwn (by omega) (by omega) hRL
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

#print axioms g9_odd_full_roster_grid0615
end
end RectangularH3.ThirdG9
