import ThirdG9StepBEvenNativeStock0945
import ThirdG9StepBWholeCut0922
import ThirdG9StepBOddCandidates1012
import ThirdG9StepBOddGlobal1012

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- The first normal bin owns the designated bridge donor and *all*
special stock before any of the mixed-tail allocation. A native complete
seed remains in it for the H/H split. The rest retains full blocks and
one carry, disjoint from this first original bin. -/
theorem g9_mixed_first_native_bin1521 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 4≤t) (hs : 0<s) (hst : s≤t)
    (pay : Fin v → ℕ) (hpay : ∀ d, pay d<t) (hclean : ∀ d, pay d=0 ∨ 3≤pay d)
    (d₀ : Fin v) (_h₀ : pay d₀=0) (H rest : ℕ)
    (hBin : 6*(t*(t-1)/2)≤H+H+1)
    (hTotal : H+H+1+rest+(∑ d,pay d)≤v*(t*(t-1)/2)+s*(s-1)/2) :
    let T := t*(t-1)/2
    let wt := g9NativeTwoSizeWeight0945 hR hc
    let B := fun d => g9NativeDonorStock0922 hR (by omega) d (pay d)
    let Sp := g9NativeSpecialStock0945 hR
    ∃ bin carry : Finset (Fin R), ∃ tail : List (Finset (Fin R)),
    ∃ seed : Fin v,
      d₀≠seed ∧ B d₀⊆bin ∧ Sp⊆bin ∧ B seed⊆bin ∧
      (∑ i∈bin,wt i)=H+H+1 ∧
      (∀ b∈tail, b=∅ ∨ ∃ d, d≠d₀ ∧ B d=b) ∧
      tail.Pairwise Disjoint ∧ (∀ b∈tail, G9CompleteStarSums0857 wt b) ∧
      (∀ b∈tail, ∑ i∈b,wt i≤T) ∧ (∑ i∈carry,wt i)≤T ∧
      Disjoint carry (g9DonorUnion0922 tail) ∧
      Disjoint bin (carry∪g9DonorUnion0922 tail) ∧
      (rest≤∑ i∈carry∪g9DonorUnion0922 tail,wt i) ∧
      bin∪(carry∪g9DonorUnion0922 tail)=Sp∪g9DonorUnion0922 ((List.finRange v).map B) := by
  classical
  dsimp only
  let T := t*(t-1)/2
  let wt := g9NativeTwoSizeWeight0945 hR hc
  let B := fun d => g9NativeDonorStock0922 hR (by omega) d (pay d)
  let Sp := g9NativeSpecialStock0945 hR
  let bs := (List.finRange v).map (fun d => if (some d₀ : Option (Fin v))=some d then ∅ else B d)
  let first := B d₀∪Sp
  let n := H+H+1-(∑ i∈first,wt i)
  obtain ⟨hPair,hFull,hCap,hBCap,hDis,hStock,hMass,_⟩ :=
    g9_even_native_stock0945 hR hc (by omega) hs hst pay hpay (some d₀) (fun d _ => hclean d)
  change (Sp::bs).Pairwise Disjoint at hPair
  change (∀ b∈Sp::bs, G9CompleteStarSums0857 wt b) at hFull
  change (∀ b∈Sp::bs, ∑ j∈b,wt j≤T) at hCap
  change (∑ i∈B d₀,wt i)≤T at hBCap
  change Disjoint (B d₀) (Sp∪g9DonorUnion0922 bs) at hDis
  change B d₀∪(Sp∪g9DonorUnion0922 bs)=Sp∪g9DonorUnion0922 ((List.finRange v).map B) at hStock
  change (∑ i∈B d₀∪(Sp∪g9DonorUnion0922 bs),wt i)+(∑ d,pay d)=
    v*T+s*(s-1)/2 at hMass
  have hSpCap : (∑ i∈Sp,wt i)≤T := hCap Sp (by simp)
  have hdSp : Disjoint (B d₀) Sp := Finset.disjoint_union_right.mp hDis |>.1
  have hDb : Disjoint (B d₀) (g9DonorUnion0922 bs) := Finset.disjoint_union_right.mp hDis |>.2
  have hSpb : Disjoint Sp (g9DonorUnion0922 bs) := by
    apply Finset.disjoint_left.mpr
    intro i hi hb
    obtain ⟨block,hblock,hbi⟩ := (g9_mem_donor_union_iff0945 _ _).mp hb
    exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hPair).1 block hblock) hi hbi
  have hFirstD : Disjoint first (g9DonorUnion0922 bs) :=
    Finset.disjoint_union_left.mpr ⟨hDb,hSpb⟩
  have hFirstCap : (∑ i∈first,wt i)≤2*T := by
    dsimp [first]
    rw [Finset.sum_union hdSp]
    omega
  rw [←Finset.union_assoc,Finset.sum_union hFirstD] at hMass
  change H+H+1+rest+(∑ d,pay d)≤v*T+s*(s-1)/2 at hTotal
  have hNeed : n+rest≤∑ i∈g9DonorUnion0922 bs,wt i := by
    dsimp [n]
    omega
  obtain ⟨whole,piv,left,carry,tail,hDecomp,_,_,hFirstMass,hLeft,hCarry,hCut,hCD,hRejoin⟩ :=
    g9_take_one_bin_whole0922 wt T bs (List.pairwise_cons.mp hPair).2
      (fun b hb => hFull b (by simp [hb])) (fun b hb => hCap b (by simp [hb])) n (by omega)
  have hWSub : whole.Sublist bs := by
    rcases hDecomp with h|⟨h,_,_⟩
    · rw [h]; exact List.sublist_append_left whole _
    · rw [h]
  have hTSub : tail.Sublist bs := by
    rcases hDecomp with h|⟨h,_,hTail⟩
    · rw [h]
      exact (List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)
    · rw [hTail]
      exact List.nil_sublist _
  let rest0 := g9DonorUnion0922 whole∪left
  let later := carry∪g9DonorUnion0922 tail
  let bin := first∪rest0
  have hSRest : rest0⊆g9DonorUnion0922 bs := by
    rw [←hRejoin]
    exact Finset.subset_union_left
  have hSLater : later⊆g9DonorUnion0922 bs := by
    rw [←hRejoin]
    exact Finset.subset_union_right
  have hdFirst : Disjoint first rest0 := hFirstD.mono_right hSRest
  have hDAll : Disjoint bin later := Finset.disjoint_union_left.mpr
    ⟨hFirstD.mono_right hSLater,hCut⟩
  have hRest : rest≤∑ i∈later,wt i := by
    rw [←hRejoin,Finset.sum_union hCut,hFirstMass] at hNeed
    change rest≤∑ i∈carry∪g9DonorUnion0922 tail,wt i
    omega
  have hBinMass : (∑ i∈bin,wt i)=H+H+1 := by
    change (∑ i∈first∪rest0,wt i)=_
    rw [Finset.sum_union hdFirst]
    change (∑ i∈first,wt i)+(∑ i∈g9DonorUnion0922 whole∪left,wt i)=_
    rw [hFirstMass]
    dsimp [n]
    omega
  have hTag (b : Finset (Fin R)) (hb : b∈bs) : b=∅ ∨ ∃ d, d≠d₀ ∧ B d=b := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
    by_cases h : d=d₀
    · left; simp [h]
    · right; exact ⟨d,h,by simp [Ne.symm h]⟩
  have hBmass (d : Fin v) : ∑ i∈B d,wt i≤T :=
    Nat.le.intro (g9_native_stock_two_size_exact_mass0945 hR hc (by omega) d (pay d) (hpay d))
  have hTpos : 0<T := by
    have hl := Nat.mul_le_mul_right (t-1) (show 2≤t by omega)
    exact Nat.div_pos (show 2≤t*(t-1) by omega) (by decide)
  have hBin0 : 4*T≤∑ i∈((∅:Finset (Fin R))∪(g9DonorUnion0922 whole∪left)),wt i := by
    rw [Finset.empty_union,hFirstMass]
    dsimp [n]
    omega
  obtain ⟨candidate,hC,hCB⟩ := g9_whole_trace_candidates1012 wt T 1 hTpos B
    (∅ : Finset (Fin R)) ∅ left whole
    (fun _ _ h => g9_native_stock_disjoint0922 hR hc (by omega) _ _ h _ _)
    hBmass (by simp) (by simp) hLeft
    (fun b hb => by
      rcases hTag b (hWSub.subset hb) with h|⟨d,_,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨d,h⟩)) hBin0
  obtain ⟨seed,hSeed⟩ := Finset.card_pos.mp (by omega : 0<candidate.card)
  have hs0 : B seed⊆rest0 := by simpa [rest0] using hCB seed hSeed
  have hne : d₀≠seed := by
    intro h
    subst seed
    obtain ⟨hBridge,_,_⟩ := g9_native_complete_seed1012 hR hc ht pay hpay hclean d₀
    exact Finset.disjoint_left.mp hdFirst (Finset.mem_union_left _ hBridge) (hs0 hBridge)
  refine ⟨bin,carry,tail,seed,hne,?_,?_,?_,hBinMass,
    fun b hb => hTag b (hTSub.subset hb),(List.pairwise_cons.mp hPair).2.sublist hTSub,
    (fun b hb => hFull b (by simp [hTSub.subset hb])),
    (fun b hb => hCap b (by simp [hTSub.subset hb])),
    hCarry,hCD,hDAll,hRest,?_⟩
  · exact fun i hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  · exact fun i hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  · exact fun i hi => Finset.mem_union_right _ (hs0 hi)
  · change (first∪rest0)∪later=_
    rw [Finset.union_assoc]
    change first∪((g9DonorUnion0922 whole∪left)∪(carry∪g9DonorUnion0922 tail))=_
    rw [hRejoin]
    exact (Finset.union_assoc _ _ _).trans hStock

end
end RectangularH3.ThirdG9
