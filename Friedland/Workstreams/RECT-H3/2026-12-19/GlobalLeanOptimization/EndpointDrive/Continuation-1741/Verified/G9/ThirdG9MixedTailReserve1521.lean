import ThirdG9StepBEvenNativeStock0945
import ThirdG9StepBOddGlobal1012
import ThirdG9StepBWholeCount0922

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- The last (mixed) bin contains no special stock. A mass of H+1
strictly exceeds its two partial fragments, so it has an actual intact
non-d₀ donor for the outgoing bridge. Its remaining mass is H. -/
theorem g9_mixed_tail_reserve1521 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 4≤t)
    (pay : Fin v → ℕ) (hpay : ∀ d, pay d<t) (hclean : ∀ d, pay d=0 ∨ 3≤pay d)
    (d₀ : Fin v) (H : ℕ) (left right : Finset (Fin R))
    (whole : List (Finset (Fin R)))
    (hTag : ∀ b∈whole, b=∅ ∨ ∃ d, d≠d₀ ∧
      g9NativeDonorStock0922 hR (by omega) d (pay d)=b)
    (hL : (∑ i∈left,g9NativeTwoSizeWeight0945 hR hc i)≤t*(t-1)/2)
    (hR' : (∑ i∈right,g9NativeTwoSizeWeight0945 hR hc i)≤t*(t-1)/2)
    (hMass : (∑ i∈left∪(g9DonorUnion0922 whole∪right),g9NativeTwoSizeWeight0945 hR hc i)=H+1)
    (hDemand : 2*(t*(t-1)/2)<H+1) :
    let bin := left∪(g9DonorUnion0922 whole∪right)
    ∃ d : Fin v, d≠d₀ ∧
      g9NativeDonorStock0922 hR (by omega) d (pay d)⊆bin ∧
      let bridge := g9NativeWeightLabel0922 hR (by omega) d 1
      bridge∈bin ∧ g9NativeTwoSizeWeight0945 hR hc bridge=1 ∧
      (∑ i∈bin.erase bridge,g9NativeTwoSizeWeight0945 hR hc i)=H := by
  classical
  dsimp only
  let wt := g9NativeTwoSizeWeight0945 hR hc
  let T := t*(t-1)/2
  let B (d : Fin v) := g9NativeDonorStock0922 hR (by omega) d (pay d)
  let bin := left∪(g9DonorUnion0922 whole∪right)
  have hHas : ∃ d : Fin v, d≠d₀ ∧ B d∈whole := by
    by_contra hn
    have hEmpty : g9DonorUnion0922 whole=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨p,hp,hip⟩ := (g9_mem_donor_union_iff0945 _ _).mp hi
      rcases hTag p hp with h|⟨d,hd,hpd⟩
      · rw [h] at hip
        exact Finset.notMem_empty _ hip
      · apply hn
        refine ⟨d,hd,?_⟩
        change g9NativeDonorStock0922 hR (by omega) d (pay d)∈whole
        rw [hpd]
        exact hp
    have hSmall := g9_stock_union_mass_add0922 wt left right
    rw [hEmpty,Finset.empty_union] at hMass
    change (∑ i∈left∪right,wt i)=H+1 at hMass
    change (∑ i∈left,wt i)≤T at hL
    change (∑ i∈right,wt i)≤T at hR'
    change 2*T<H+1 at hDemand
    omega
  obtain ⟨d,hd,hB⟩ := hHas
  have hSub : B d⊆bin := by
    intro i hi
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (g9_donor_mem_union0922 i (B d) whole hi hB))
  obtain ⟨hb,hwt,_⟩ := g9_native_complete_seed1012 hR hc ht pay hpay hclean d
  let bridge := g9NativeWeightLabel0922 hR (by omega) d 1
  have hIn : bridge∈bin := hSub hb
  have hEx := Finset.sum_erase_add (f:=wt) (s:=bin) hIn
  change (∑ i∈bin.erase bridge,wt i)+wt bridge=∑ i∈bin,wt i at hEx
  change (∑ i∈bin,wt i)=H+1 at hMass
  refine ⟨d,hd,hSub,hIn,hwt,?_⟩
  change wt bridge=1 at hwt
  rw [hwt,hMass] at hEx
  change (∑ i∈bin.erase bridge,wt i)=H
  omega

end
end RectangularH3.ThirdG9
