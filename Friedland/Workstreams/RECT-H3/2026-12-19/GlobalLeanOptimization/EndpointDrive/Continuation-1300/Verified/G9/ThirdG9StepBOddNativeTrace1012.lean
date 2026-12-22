import ThirdG9StepBOddCandidates1012
import ThirdG9StepBOddGlobal1012

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Starting with one native stock and no exceptional donor, construct
all normal odd bins and simultaneously split them with distinct clean
bridges. The mixed final bin with smaller/different demand is separate. -/
theorem g9_odd_native_trace1012 {u s v t R c m H : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 4≤t) (hs : 0<s) (hst : s≤t)
    (pay : Fin v → ℕ) (hpay : ∀ d, pay d<t)
    (hclean : ∀ d, pay d=0 ∨ 3≤pay d)
    (hBin : 5*(t*(t-1)/2)≤H+H+1)
    (hTotal : m*(H+H+1)+(∑ d,pay d)≤v*(t*(t-1)/2)+s*(s-1)/2) :
    let ht0 : 0<t := by omega
    let wt := g9NativeTwoSizeWeight0945 hR hc
    ∃ bin : Fin m → Finset (Fin R), ∃ reserve seed : Fin m → Fin v,
      Pairwise (fun i j => Disjoint (bin i) (bin j)) ∧
      Function.Injective reserve ∧ Function.Injective seed ∧
      (∀ i j, reserve i≠seed j) ∧
      (∀ i, (∑ j∈bin i,wt j)=H+H+1) ∧
      (∀ i, bin i ⊆ g9DonorUnion0922
        (g9NativeSpecialStock0945 hR ::
          (List.finRange v).map (fun d => g9NativeDonorStock0922 hR ht0 d (pay d)))) ∧
      (∀ i, g9NativeDonorStock0922 hR ht0 (reserve i) (pay (reserve i)) ⊆ bin i ∧
            g9NativeDonorStock0922 hR ht0 (seed i) (pay (seed i)) ⊆ bin i) ∧
      ∃ left right : Fin m → Finset (Fin R),
        ∀ i, let bridge := g9NativeWeightLabel0922 hR ht0 (reserve i) 1
        bridge∈bin i ∧ wt bridge=1 ∧
        Disjoint (left i) (right i) ∧ left i∪right i=(bin i).erase bridge ∧
        (∑ j∈left i,wt j)=H ∧ (∑ j∈right i,wt j)=H := by
  classical
  dsimp only
  let ht0 : 0<t := by omega
  let wt := g9NativeTwoSizeWeight0945 hR hc
  let T := t*(t-1)/2
  let B (d : Fin v) := g9NativeDonorStock0922 hR ht0 d (pay d)
  let S := g9NativeSpecialStock0945 hR
  let bs := S::(List.finRange v).map B
  let wants := List.replicate m (H+H+1)
  obtain ⟨hPair,hFull,hCap,_,_,_,hMass,_⟩ :=
    g9_even_native_stock0945 hR hc (by omega) hs hst pay hpay none (fun d _ => hclean d)
  change (∑ j∈∅∪g9DonorUnion0922 bs,wt j)+(∑ d,pay d)=v*T+s*(s-1)/2 at hMass
  have hWant : ∀ n∈wants,T≤n := by
    intro n hn
    rw [List.eq_of_mem_replicate hn]
    change 5*T≤H+H+1 at hBin
    omega
  have hSum : wants.sum≤∑ j∈∅∪g9DonorUnion0922 bs,wt j := by
    simp only [wants,List.sum_replicate,Nat.nsmul_eq_mul]
    change m*(H+H+1)+(∑ d,pay d)≤v*T+s*(s-1)/2 at hTotal
    omega
  obtain ⟨tr,hSep,hMasses,hUnion,hTrace⟩ :=
    g9_ordered_whole_trace1012 wt T wants hWant ∅ bs hPair hFull hCap
      (by simp) (by simp) hSum
  have hLen : tr.length=m := by simpa [wants] using congrArg List.length hMasses
  let ix (i : Fin m) : Fin tr.length := Fin.cast hLen.symm i
  let bin (i : Fin m) := (tr.get (ix i)).1
  have hBP : Pairwise (fun i j => Disjoint (bin i) (bin j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with hl|hr
    · have hi : i.val<tr.length := (ix i).isLt
      have hj : j.val<tr.length := (ix j).isLt
      have h' := List.pairwise_iff_getElem.mp hSep i.val j.val
        (by simpa using hi) (by simpa using hj) hl
      simpa [bin,ix] using h'
    · have hi : i.val<tr.length := (ix i).isLt
      have hj : j.val<tr.length := (ix j).isLt
      have h' := List.pairwise_iff_getElem.mp hSep j.val i.val
        (by simpa using hj) (by simpa using hi) hr
      simpa [bin,ix] using h'.symm
  have hm (i : Fin m) : (∑ j∈bin i,wt j)=H+H+1 := by
    have hi : i.val<tr.length := (ix i).isLt
    have hh := congrArg (fun l : List ℕ => l[i.val]?) hMasses
    simpa [wants,bin,ix,List.getElem?_eq_getElem hi,i.isLt] using hh
  have htPos : 0<T := by
    have hn := Nat.mul_le_mul_right (t-1) (show 2≤t by omega)
    have hh : 2≤2*(t-1) := by omega
    exact Nat.div_pos (hh.trans hn) (by decide)
  have hNatCap (d) : (∑ j∈B d,wt j)≤T := by
    have hh := g9_native_stock_two_size_exact_mass0945 hR hc ht0 d (pay d) (hpay d)
    exact Nat.le.intro hh
  have hS : (∑ j∈S,wt j)≤T := hCap S (List.mem_cons_self ..)
  have hChoose (i : Fin m) : ∃ D : Finset (Fin v), 2≤D.card ∧
      (∀ d∈D,B d⊆bin i) := by
    let p := tr.get (ix i)
    obtain ⟨_,hWhole,cL,cR,he,hl,hr⟩ := hTrace p (List.get_mem _ _)
    have hTag (b) (hb : b∈p.2) : b=∅ ∨ b=S ∨ ∃ d,B d=b := by
      have hm := hWhole b hb
      change b∈S::(List.finRange v).map B at hm
      rcases List.mem_cons.mp hm with h|h
      · exact Or.inr (Or.inl h)
      · obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
        exact Or.inr (Or.inr ⟨d,rfl⟩)
    have hLoc : (2+3)*T≤∑ j∈cL∪(g9DonorUnion0922 p.2∪cR),wt j := by
      rw [←he,hm i]
      exact hBin
    obtain ⟨D,hD,hCov⟩ := g9_whole_trace_candidates1012 wt T 2 htPos B S cL cR p.2
      (fun i j h => g9_native_stock_disjoint0922 hR hc ht0 i j h (pay i) (pay j))
      hNatCap hS hl hr hTag hLoc
    refine ⟨D,hD,fun d hd => ?_⟩
    change B d ⊆ p.1
    rw [he]
    exact hCov d hd
  choose cand hcard hStocks using hChoose
  have hBound (i : Fin m) (j : Fin R) (_ : j∈bin i) : wt j≤t-1 := by
    unfold wt g9NativeTwoSizeWeight0945
    split
    · omega
    · unfold g9NativeOriginalWeight0922
      omega
  obtain ⟨reserve,seed,hri,hsi,hsep,hStocksUsed,left,right,hSplit⟩ :=
    g9_all_odd_clean_splits1012 hR hc ht pay hpay hclean H bin cand hBP hcard hStocks hm hBound
  have hHeld (i : Fin m) : bin i ⊆ g9DonorUnion0922 bs := by
    intro j hj
    have hmem : j ∈ g9DonorUnion0922 (tr.map Prod.fst) :=
      g9_donor_mem_union0922 j (bin i) _ hj (List.mem_map.mpr ⟨tr.get (ix i), List.get_mem _ _, rfl⟩)
    simpa using hUnion hmem
  exact ⟨bin,reserve,seed,hBP,hri,hsi,hsep,hm,hHeld,fun i => ⟨hStocks i _ (hStocksUsed i).1, hStocks i _ (hStocksUsed i).2⟩,left,right,hSplit⟩

end
end RectangularH3.ThirdG9
