import ThirdG9MixedActualBudget1616
import ThirdG9MixedSpecialNativeBook1616
import ThirdG9MixedCycleStocks1616
import ThirdG9MixedCycleMasks1616
import ThirdG9MixedLiteralActual1741
import ThirdG9NormalInMixedCycleLocal1616
import ThirdG9StepBPaymentLedger0945
import ThirdG9FullOwnerNativeBin0922
import ThirdG9OriginalGridReadback0857

namespace RectangularH3.ThirdG9
open MvPolynomial
open scoped BigOperators
noncomputable section

/-- Wide odd-demand G9 with an odd ordinary roster. A single floor-paid
special book supplies the genuine mixed pair, with all remaining bins
sharing one original native stock allocation and the actual raw ring. -/
theorem g9_mixed_native_grid1616 {a b c R u q v t L : ℕ}
    (hR : R=u+(t-q)+(v+1)*t) (hc : c=u+1+(v+1))
    (ht : 6≤t) (hq : 1≤q) (hqt : q≤t-2)
    (ha : 2*t+1≤a) (hab : a≤b) (hbc : b<c) (htR : t≤R)
    (hL : L+2=a+b) (hFour : 4*t≤L)
    (hGap : R+t*(L-t+1)=a*b) (hCritical : a*b*c≤R*(L+c))
    (hOdd : ((t-1)*(L-t))%2=1) (hu : u%2=1) (hu3 : 3≤u) :
    GridSpan a b c R := by
  classical
  let own := g9NativePhysicalOwners0331 hR hc
  let key := g9NativeChronologicalKey0453 hR
  let recv := g9OddNativeReceiverBin0857 hc
  let P := g9NativeSpecialReceiver0922 hc
  let p : Fin u := ⟨u-1,by omega⟩
  let Q := g9NativeSingletonReceiver0922 hc p
  let q₁ : Fin (v+1) := 0
  let bridgeP := g9NativeWeightLabel0922 hR (by omega) q₁ 1
  let endP := g9NativeWeightLabel0922 hR (by omega) q₁ 0
  let β := g9NativeMarkEquiv0331 u (t-q) (v+1) t R hR (.inl p)
  let W := (((Finset.univ.filter (fun x => own x≠P)).erase β).erase endP).erase bridgeP
  let ord := g9RestrictedChronological0453 key W
  let part := fun j : ℕ => if hj : j<W.card then own (ord ⟨j,hj⟩).val else P
  let T := g9_native_t_donor0453 hc
  let D := (t-1)*(L-t)
  let H := D/2
  let M := u/2
  let N := M-1
  let last := Fin.last M
  let e : Fin (M+1) ≃ Fin (N+2) := finCongr (by dsimp [M,N]; omega)
  let E := G9NativeOrderedEdges1034 own key
  let picks : E → G9WeightedPick2342 (fun i => Pi.single (own i) 1) (fun i => (key i).val) :=
    g9_native_weighted_pick1034 own key
  let l := fun x : E => (picks x).earlier
  let k := fun x : E => (picks x).later
  let rev := fun x : E => (picks x).reverse
  obtain ⟨hOddSp,hSpare,hMassCap,hTailCap,hTotal⟩ :=
    g9_mixed_cycle_actual_budget1616 ht (by omega) hFour hL (by omega) hab htR hbc
      hR hc hGap hCritical hOdd hu
  obtain ⟨slot,hPay,hClean,hPay0,hPaySum,hShapeMass,hShapes,hLegal,hRead⟩ :=
    g9_mixed_special_native_book1616 hR hc ht hFour hq hqt (by simpa using hSpare) hOddSp q₁ p
  let shape := g8_original_star_shape0245 part slot
  let pay := fun d => (shape (T d)).degree
  let B := fun d => g9NativeDonorStock0922 hR (by omega) d (pay d)
  let Sp := g9NativeSpecialStock0945 hR
  let paid := (Finset.univ.filter (fun d => 0<pay d)).image
    (fun d => g9NativeWeightLabel0922 hR (by omega) d (pay d))
  have hD : D=H+H+1 := by change D%2=1 at hOdd; dsimp [H]; omega
  have hTot : (N+1)*(H+H+1)+(H+1)+(∑ d,pay d) ≤
      (v+1)*(t*(t-1)/2)+(t-q)*(t-q-1)/2 := by
    change (u/2)*D+(H+1)+q*(L-2*t+q+1)/2≤_ at hTotal
    rw [show N+1=u/2 by dsimp [N,M]; omega,←hD,show (∑ d,pay d)=_ from hPaySum]
    exact hTotal
  obtain ⟨b0,l0,r0,d0,hSep0,hD0,hSp0,hR0,hU0,hB0,hDis0,hSplit0,hWL0,hWR0,hLM0,hMSp0⟩ :=
    g9_mixed_cycle_stocks1616 hR hc (by omega) (by omega) (by omega) pay hPay hClean q₁ hPay0
      N H (by rw [←hD]; exact hMassCap) hTailCap hTot
  let bin := b0 ∘ e
  let left := l0 ∘ e
  let right := r0 ∘ e
  let reserve := d0 ∘ e
  let bridge := fun j => g9NativeWeightLabel0922 hR (by omega) (reserve j) 1
  have he0 : e 0=0 := by apply Fin.ext; rfl
  have helast : e last=Fin.last (N+1) := by apply Fin.ext; change M=N+1; dsimp [N,M]; omega
  have hSep : Pairwise (fun i j => Disjoint (bin i) (bin j)) :=
    fun _ _ h => hSep0 (fun h' => h (e.injective h'))
  obtain ⟨_,_,hPaidSep⟩ := g9_native_paid_centers_ledger0945 hR hc (by omega) pay hPay
  have hPaid (j : Fin (M+1)) : Disjoint paid (bin j) := by
    apply hPaidSep.mono_right
    intro i hi
    have h := hU0 _ hi
    change i∈Sp∪g9DonorUnion0922 ((List.finRange (v+1)).map B) at h
    rwa [Finset.union_comm] at h
  obtain ⟨target,star,hTarget,hLeft,hRight,hBridge,hSpTarget⟩ :=
    g9_mixed_cycle_masks1616 hc hu paid bin left right bridge hPaid hSep
      (fun j => hB0 (e j)) (fun j => hDis0 (e j)) (fun j => hSplit0 (e j))
  have hSource : g9OddBridgeSource0857 last=0 := by
    apply Fin.ext
    change (if M+1<M+1 then M+1 else 0)=0
    simp
  have hIncoming : reserve (g9OddBridgeSource0857 last)=q₁ := by
    rw [hSource]
    change d0 (e 0)=q₁
    rwa [he0]
  have hNoSp (x : Fin R) (hx : x∈right last) : own x≠P := by
    have hX : x∈g9DonorUnion0922 (Sp::((List.finRange (v+1)).map B)) :=
      hU0 _ ((Finset.mem_erase.mp (show x∈(b0 (e last)).erase _ by
        rw [←hSplit0]
        exact Finset.mem_union_right _ hx)).2)
    change x∈Sp∪g9DonorUnion0922 ((List.finRange (v+1)).map B) at hX
    rcases Finset.mem_union.mp hX with hSpX|hBX
    · have hr : x∈r0 (Fin.last (N+1)) := by
        change x∈r0 (e last) at hx
        rwa [helast] at hx
      exact (Finset.disjoint_left.mp hMSp0 hr hSpX).elim
    · obtain ⟨D',hD',hMem⟩ := (g9_mem_donor_union_iff0945 _ _).mp hBX
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hD'
      have heq : own x=T d := g9_native_stock_owner0945 hR hc (by omega) d (pay d) x hMem
      intro hn
      have h := congrArg Fin.val (heq.symm.trans hn)
      change u+1+d.val=u at h
      omega
  have hRL : R=t+(a-t)*(b-t) := by
    have hh := (g9_native_special_exact_area1057 (q:=0) (by omega) (by omega) (by omega) htR hL hFour hGap).1
    have h : R-t=(a-t)*(b-t) := by simpa using hh
    omega
  have hV := (g9_stepB_donor_budget0857 (by omega) (by omega) hFour (by omega) hR hc hGap hCritical).2.2
  let Sel (x : Fin c) := G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l (recv x)
  let Rows (x : Fin c) := g9LiteralBinReceivers0857 recv (recv x)
  let sel (x : Fin c) : Sel x → G9Col0412 a b c R E := Subtype.val
  have hsel (x : Fin c) (y : Sel x) :
      g9LiteralColumnInside0412 (Rows x) own (g9LiteralMaskedExtra0857 target) l (sel x y) :=
    g9_literal_masked_bin_hsel0857 recv own star target hTarget l (recv x) y
  have hCov (x : Fin c) : ∃ y, x∈Rows y := ⟨x,by simp [Rows,g9LiteralBinReceivers0857]⟩
  have hLocal (x : Fin c) :
      ∃ raw : G9SameOriginalRaw0412 a b R → ℂ,
      Function.Surjective ((g9OriginalRawBlock0453 own (g9LiteralMaskedExtra0857 target)
        l k rev (Rows x) (sel x)).map (eval raw)).mulVec := by
    by_cases hx : x.val<u-1
    · let j : Fin M := ⟨x.val/2,by dsimp [M]; omega⟩
      let A := g9OddPairAxis1300 (by omega : u<c) j false
      let C := g9OddPairAxis1300 (by omega : u<c) j true
      have hj : j.castSucc.val<u/2 := j.isLt
      have hL' : g9MixedCycleAxis1616 hc hu false j.castSucc=A := by
        unfold g9MixedCycleAxis1616
        rw [dif_pos hj]
        rfl
      have hR' : g9MixedCycleAxis1616 hc hu true j.castSucc=C := by
        unfold g9MixedCycleAxis1616
        rw [dif_pos hj]
        rfl
      have hPairSame : recv A=recv C := (g9_odd_native_pair_axes1328 hc j).2.2.2
      have hRX : recv x=recv A := by
        by_cases hu0 : x.val%2=0
        · apply congrArg recv
          apply Fin.ext
          change x.val=2*(x.val/2)
          omega
        · refine Eq.trans (congrArg recv (show x=C from Fin.ext ?_)) hPairSame.symm
          change x.val=2*(x.val/2)+1
          omega
      have hRow : Rows x={A,C} := by
        change g9LiteralBinReceivers0857 recv (recv x)={A,C}
        rw [hRX]
        exact g9_odd_pair_receivers1444 hc j
      have hNotLast : e j.castSucc ≠ Fin.last (N+1) := by
        rw [←helast]
        intro he
        have he' := congrArg Fin.val (e.injective he)
        change j.val=M at he'
        omega
      have hSame := g9_normal_in_mixed_cycle_local1616 (a:=a) (b:=b) hR hc (by omega)
        (show 2≤M+1 by dsimp [M]; omega) (by omega : t-q≤t) hL hFour ha hab (by omega) hGap hOdd pay
        bin reserve hPay hClean hSep (fun ix => hR0 (e ix)) (fun ix => hU0 (e ix)) j
        (left j.castSucc) (right j.castSucc)
        (fun i hi => Finset.mem_of_mem_erase (by
          rw [←show left j.castSucc∪right j.castSucc=(bin j.castSucc).erase (bridge j.castSucc) from hSplit0 _]
          exact Finset.mem_union_left _ hi))
        (fun i hi => Finset.mem_of_mem_erase (by
          rw [←show left j.castSucc∪right j.castSucc=(bin j.castSucc).erase (bridge j.castSucc) from hSplit0 _]
          exact Finset.mem_union_right _ hi))
        (hWL0 _ hNotLast) (hWR0 _) target star hTarget
        (fun i hi => (hLeft _ i hi).trans (show {g9MixedCycleAxis1616 hc hu false j.castSucc}={A} by rw [hL']))
        (fun i hi => (hRight _ i hi).trans (show {g9MixedCycleAxis1616 hc hu true j.castSucc}={C} by rw [hR']))
        (by
          change target (g9NativeWeightLabel0922 hR (by omega)
            (reserve (g9OddBridgeSource0857 j.castSucc)) 1)={A,C}
          rw [←hL',←hR']
          exact hBridge j.castSucc)
      dsimp only [sel,Sel]
      rw [hRow,hRX]
      exact hSame
    by_cases hm : x.val≤u
    · have hRowsM := (g9_mixed_receiver_rows1521 hc hu).2.2
      have hSame : recv x=recv P := by
        by_cases hh : x.val=u
        · exact congrArg recv (Fin.ext hh)
        · exact (congrArg recv (show x=Q from Fin.ext (by change x.val=u-1; omega))).trans
            (g9_mixed_receiver_rows1521 hc hu).2.1.symm
      have hRow : Rows x={P,Q} := by
        change g9LiteralBinReceivers0857 recv (recv x)={P,Q}
        rw [hSame]
        exact hRowsM
      have hP' : g9MixedCycleAxis1616 hc hu false last=P := by
        unfold g9MixedCycleAxis1616
        rw [dif_neg (show ¬last.val<u/2 by exact Nat.lt_irrefl _)]
        rfl
      have hQ' : g9MixedCycleAxis1616 hc hu true last=Q := by
        unfold g9MixedCycleAxis1616
        rw [dif_neg (show ¬last.val<u/2 by exact Nat.lt_irrefl _)]
        rfl
      let F : G9MixedLiteralFrame1741 u (v+1) t q R c :=
        ⟨hR,hc,ht,hqt,hu,q₁,right last,target,star⟩
      have hChosen : F.chosen⊆bin last := by
        intro i hi
        apply Finset.mem_of_mem_erase (show i∈(bin last).erase (bridge last) from ?_)
        rw [←show left last∪right last=(bin last).erase (bridge last) from hSplit0 _]
        exact Finset.mem_union_right _ hi
      let C : G9MixedLiteralCycle1741 F L (M+1) :=
        ⟨by dsimp [M]; omega,pay,bin,reserve,last,hIncoming.symm,
          hPay,hClean,hSep,(fun ix => hR0 (e ix)),(fun ix => hU0 (e ix)),
          hChosen,hNoSp,hWR0 _⟩
      have hBP (ix : Fin F.WP.card)
          (hi : g8_original_star_selector0245 F.partP slot ix.val) :
          F.target (F.ordP ix).val={F.P} := by
        obtain ⟨d,_,hd,he⟩ := hRead ix hi
        apply hSpTarget
        exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,he.symm⟩
      let Bk : G9MixedLiteralSpecialBook1741 F L := ⟨slot,hLegal,hShapeMass,hBP⟩
      have hBQ : ∀ i∈F.chosen, F.target i={F.Q} := by
        intro i hi
        change target i={Q}
        exact (hRight last i hi).trans (by rw [hQ'])
      have hBF : F.target F.pen={F.P,F.Q} := by
        have hh := hBridge last
        rw [hP',hQ'] at hh
        change target (g9NativeWeightLabel0922 hR (by omega) (reserve (g9OddBridgeSource0857 last)) 1)={P,Q} at hh
        rwa [hIncoming] at hh
      have hM : F.Local a b :=
        g9_mixed_literal_actual1741 F C Bk hq ha hab hL hFour hGap hV htR hOdd hTarget hBQ hBF
      dsimp only [sel,Sel]
      rw [hRow,hSame]
      exact hM
    · have hU : u<x.val := by omega
      have hUpper := x.isLt
      let d : Fin (v+1) := ⟨x.val-u-1,by omega⟩
      have hEq : T d=x := by
        apply Fin.ext
        change u+1+(x.val-u-1)=x.val
        omega
      have hD : g9LiteralBinReceivers0857 recv (recv (T d))={T d} := by
        ext y
        simp only [g9LiteralBinReceivers0857,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        rw [g9_odd_native_bin_eq0857 hc]
        have ht0 : u<(T d).val := by change u<u+1+d.val; omega
        constructor
        · rintro (⟨_,hf,_⟩|⟨_,he⟩)
          · omega
          · exact he
        · intro he
          subst y
          exact Or.inr ⟨ht0,rfl⟩
      have hJ := g9_full_owner_native_bin_hlocal0922 (a:=a) (b:=b) recv own star target
        l k rev (T d) (g9_native_t_labels0453 hR d) hD (g9_native_t_labels_owner0453 hR hc d)
        (by omega) (by omega) hRL
      rwa [hEq] at hJ
  exact g9_grid_of_literal_original_locals0857 own (g9LiteralMaskedExtra0857 target)
    (fun i => (key i).val) picks Rows sel hsel hCov hLocal

end
end RectangularH3.ThirdG9
