import ThirdG9MixedFirstBin1521
import ThirdG9MixedTailReserve1521
import ThirdG9MixedResidualTrace1616

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Actual odd mixed cycle on one disjoint native allocation. Bin zero
holds the designated omitted donor; the final outgoing donor is in the
mixed bin, and both ends account for one moved original weight-1 mark. -/
theorem g9_mixed_cycle_stocks1616 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 4≤t) (hs : 0<s) (hst : s≤t)
    (pay : Fin v → ℕ) (hpay : ∀ d, pay d<t) (hclean : ∀ d, pay d=0 ∨ 3≤pay d)
    (d₀ : Fin v) (h₀ : pay d₀=0) (N H : ℕ)
    (hNormal : 6*(t*(t-1)/2)≤H+H+1) (hMixed : 2*(t*(t-1)/2)<H+1)
    (hTotal : (N+1)*(H+H+1)+(H+1)+(∑ d,pay d)≤v*(t*(t-1)/2)+s*(s-1)/2) :
    let wt := g9NativeTwoSizeWeight0945 hR hc
    let B := fun d => g9NativeDonorStock0922 hR (by omega) d (pay d)
    let Sp := g9NativeSpecialStock0945 hR
    let last := Fin.last (N+1)
    ∃ bin left right : Fin (N+2) → Finset (Fin R), ∃ res : Fin (N+2) → Fin v,
      let bridge := fun j => g9NativeWeightLabel0922 hR (by omega) (res j) 1
      Pairwise (fun i j => Disjoint (bin i) (bin j)) ∧ res 0=d₀ ∧ Sp⊆bin 0 ∧
      (∀ i, B (res i)⊆bin i) ∧
      (∀ i, bin i⊆g9DonorUnion0922 (Sp::((List.finRange v).map B))) ∧
      (∀ i, bridge i∈bin i) ∧
      (∀ i, Disjoint (left i) (right i)) ∧
      (∀ i, left i∪right i=(bin i).erase (bridge i)) ∧
      (∀ i≠last, (∑ j∈left i,wt j)=H) ∧
      (∀ i, (∑ j∈right i,wt j)=H) ∧ left last=∅ ∧
      Disjoint (right last) Sp := by
  classical
  dsimp only
  let T := t*(t-1)/2
  let wt := g9NativeTwoSizeWeight0945 hR hc
  let B := fun d => g9NativeDonorStock0922 hR (by omega) d (pay d)
  let Sp := g9NativeSpecialStock0945 hR
  let D := H+H+1
  let last := Fin.last (N+1)
  let orig := Sp∪g9DonorUnion0922 ((List.finRange v).map B)
  have hTotal' : D+(N*D+(H+1))+(∑ d,pay d)≤v*T+s*(s-1)/2 := by
    change (N+1)*D+(H+1)+(∑ d,pay d)≤v*T+s*(s-1)/2 at hTotal
    rw [Nat.add_mul,Nat.one_mul] at hTotal
    omega
  obtain ⟨first,carry,tail,seed,hSeedDiff,hFirst,hSp,hSeed,hFirstMass,hTag,hPair,hFull,hCap,hCarry,
    hD,hFirstLater,hLaterMass,hOrig⟩ :=
    g9_mixed_first_native_bin1521 hR hc ht hs hst pay hpay hclean d₀ h₀ H (N*D+(H+1)) hNormal hTotal'
  obtain ⟨normal,a₀,b₀,whole,hNormPair,hNormMix,hNSub,hMSub,hNormMass,hCand,hMixMass,hMTag,hAL,hBL⟩ :=
    g9_mixed_residual_trace1616 hR hc ht pay hpay d₀ N H carry tail hTag hPair hFull
      hCap hCarry hD (by omega) hMixed hLaterMass
  let mixed := a₀∪(g9DonorUnion0922 whole∪b₀)
  have hWeight (i : Fin R) : wt i≤t-1 := by
    unfold wt g9NativeTwoSizeWeight0945
    split
    · omega
    · unfold g9NativeOriginalWeight0922
      omega
  choose can hCard hStock using hCand
  obtain ⟨resN,seedN,_,_,_,hOwners,leftN,rightN,hNormSplit⟩ :=
    g9_all_odd_clean_splits1012 hR hc ht pay hpay hclean H normal can hNormPair hCard hStock
      hNormMass (fun _ i _ => hWeight i)
  obtain ⟨resM,_,hRStock,hRBridge,hRWeight,hRightM⟩ :=
    g9_mixed_tail_reserve1521 hR hc ht pay hpay hclean d₀ H a₀ b₀ whole hMTag
      hAL hBL hMixMass hMixed
  let bridge₀ := g9NativeWeightLabel0922 hR (by omega) d₀ 1
  let bridgeM := g9NativeWeightLabel0922 hR (by omega) resM 1
  obtain ⟨hB0,hW0,_⟩ := g9_native_complete_seed1012 hR hc ht pay hpay hclean d₀
  obtain ⟨_,_,hBSeed⟩ := g9_native_complete_seed1012 hR hc ht pay hpay hclean seed
  have hBridge₀ : bridge₀∈first := hFirst hB0
  have hDs : Disjoint (B d₀) (B seed) :=
    g9_native_stock_disjoint0922 hR hc (by omega) _ _ hSeedDiff _ _
  have hLSeed : B seed⊆first.erase bridge₀ := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_,hSeed hx⟩
    intro h
    change bridge₀∈B d₀ at hB0
    exact Finset.disjoint_left.mp hDs hB0 (show bridge₀∈B seed from h ▸ hx)
  obtain ⟨left₀,right₀,hDis₀,hSplit₀,hWL₀,hWR₀,_,_⟩ :=
    g9_odd_paired_split_literal0922 wt first (B seed) bridge₀ H hBridge₀ hW0 hFirstMass hLSeed
      (g9_native_nonexceptional_complete0945 hR hc (by omega) seed _ (hclean seed))
      (fun x _ => (hWeight x).trans (hBSeed.trans (Nat.le_add_right _ _)))
  let bins : Fin (N+2) → Finset (Fin R) := Fin.cons first (Fin.snoc normal mixed)
  let left : Fin (N+2) → Finset (Fin R) := Fin.cons left₀ (Fin.snoc leftN ∅)
  let right : Fin (N+2) → Finset (Fin R) := Fin.cons right₀ (Fin.snoc rightN (mixed.erase bridgeM))
  let res : Fin (N+2) → Fin v := Fin.cons d₀ (Fin.snoc resN resM)
  let bridge := fun j => g9NativeWeightLabel0922 hR (by omega) (res j) 1
  let ni (j : Fin N) : Fin (N+2) := j.castSucc.succ
  have hmi : (Fin.last N).succ=last := by apply Fin.ext; rfl
  have hDecomp (j : Fin (N+2)) : j=0 ∨ (∃ i, j=ni i) ∨ j=last := by
    refine Fin.cases (Or.inl rfl) (fun j => ?_) j
    refine Fin.lastCases ?_ (fun i => Or.inr (Or.inl ⟨i,rfl⟩)) j
    exact Or.inr (Or.inr hmi)
  have hBin0 : bins 0=first := by simp [bins]
  have hBinN (j) : bins (ni j)=normal j := by simp [bins,ni]
  have hBinM : bins last=mixed := by simp [bins,←hmi]
  have hL0 : left 0=left₀ := by simp [left]
  have hLN (j) : left (ni j)=leftN j := by simp [left,ni]
  have hLM : left last=∅ := by simp [left,←hmi]
  have hR0 : right 0=right₀ := by simp [right]
  have hRN (j) : right (ni j)=rightN j := by simp [right,ni]
  have hRM : right last=mixed.erase bridgeM := by simp [right,←hmi]
  have hRes0 : res 0=d₀ := by simp [res]
  have hResN (j) : res (ni j)=resN j := by simp [res,ni]
  have hResM : res last=resM := by simp [res,←hmi]
  have hB0' : bridge 0=bridge₀ := by simp [bridge,hRes0,bridge₀]
  have hBN (j) : bridge (ni j)=g9NativeWeightLabel0922 hR (by omega) (resN j) 1 := by simp [bridge,hResN]
  have hBM : bridge last=bridgeM := by simp [bridge,hResM,bridgeM]
  have hPair' : Pairwise (fun i j => Disjoint (bins i) (bins j)) := by
    intro i j h
    rcases hDecomp i with rfl|⟨i,rfl⟩|rfl <;> rcases hDecomp j with rfl|⟨j,rfl⟩|rfl
    · exact (h rfl).elim
    · rw [hBin0,hBinN]; exact hFirstLater.mono_right (hNSub j)
    · rw [hBin0,hBinM]; exact hFirstLater.mono_right hMSub
    · rw [hBinN,hBin0]; exact (hFirstLater.mono_right (hNSub i)).symm
    · rw [hBinN,hBinN]; exact hNormPair (fun e => h (congrArg ni e))
    · rw [hBinN,hBinM]; exact hNormMix i
    · rw [hBinM,hBin0]; exact (hFirstLater.mono_right hMSub).symm
    · rw [hBinM,hBinN]; exact (hNormMix j).symm
    · exact (h rfl).elim
  have hRightSp : Disjoint (right last) Sp := by
    rw [hRM]
    exact (hFirstLater.mono_left hSp |>.mono_right hMSub |>.symm).mono_left (Finset.erase_subset _ _)
  refine ⟨bins,left,right,res,hPair',hRes0,by rwa [hBin0],?_,?_,?_,?_,?_,?_,?_,hLM,hRightSp⟩
  · intro j
    rcases hDecomp j with rfl|⟨i,rfl⟩|rfl
    · simpa only [hRes0,hBin0] using hFirst
    · simpa only [hResN,hBinN] using hStock i _ (hOwners i).1
    · simpa only [hResM,hBinM] using hRStock
  · have hFirstOrig : first⊆orig := by
      change first⊆Sp∪g9DonorUnion0922 ((List.finRange v).map B)
      rw [←hOrig]; exact Finset.subset_union_left
    have hLaterOrig : carry∪g9DonorUnion0922 tail⊆orig := by
      change carry∪g9DonorUnion0922 tail⊆Sp∪g9DonorUnion0922 ((List.finRange v).map B)
      rw [←hOrig]; exact Finset.subset_union_right
    intro j
    change bins j⊆orig
    rcases hDecomp j with rfl|⟨i,rfl⟩|rfl
    · simpa only [hBin0] using hFirstOrig
    · simpa only [hBinN] using (hNSub i).trans hLaterOrig
    · simpa only [hBinM] using hMSub.trans hLaterOrig
  · intro j
    change bridge j∈bins j
    rcases hDecomp j with rfl|⟨i,rfl⟩|rfl
    · simpa only [hB0',hBin0] using hBridge₀
    · simpa only [hBN,hBinN] using (hNormSplit i).1
    · simpa only [hBM,hBinM] using hRBridge
  · intro j
    rcases hDecomp j with rfl|⟨i,rfl⟩|rfl
    · simpa only [hL0,hR0] using hDis₀
    · simpa only [hLN,hRN] using (hNormSplit i).2.2.1
    · rw [hLM]; exact Finset.disjoint_empty_left _
  · intro j
    change left j∪right j=(bins j).erase (bridge j)
    rcases hDecomp j with rfl|⟨i,rfl⟩|rfl
    · simpa only [hL0,hR0,hB0',hBin0] using hSplit₀
    · simpa only [hLN,hRN,hBN,hBinN] using (hNormSplit i).2.2.2.1
    · rw [hLM,hRM,hBinM,hBM,Finset.empty_union]
  · intro j hj
    rcases hDecomp j with rfl|⟨i,rfl⟩|rfl
    · simpa only [hL0] using hWL₀
    · simpa only [hLN] using (hNormSplit i).2.2.2.2.1
    · exact (hj rfl).elim
  · intro j
    rcases hDecomp j with rfl|⟨i,rfl⟩|rfl
    · simpa only [hR0] using hWR₀
    · simpa only [hRN] using (hNormSplit i).2.2.2.2.2
    · simpa only [hRM] using hRightM

end
end RectangularH3.ThirdG9
