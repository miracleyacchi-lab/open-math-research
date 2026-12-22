import Five78ExcludedP310450
import P31SmallDeficitResidual0450
namespace RectangularH3.Backwards107

theorem no_five_odd_bottom_rank_top_p31_0450 {b c : ℕ}
    (hs : Strict 5 b c) (hb : b%2=1) (hc : c=b+1)
    (htop : c=smallRankHigh0225 5 b (expected 5 b c)) :
    ¬scopeAfterOddFiveBottom0411 5 b c := by
  intro hp
  by_cases hbig : 10≤b
  · let m:=b/2
    have hm : 5≤m := by dsimp [m]; omega
    exact hp.2.2 ⟨m,hm,rfl,by dsimp [m];omega,by dsimp [m];omega⟩
  · have hcases : b=5 ∨ b=7 ∨ b=9 := by have:=hs.ordered₁;omega
    rcases hcases with rfl|rfl|rfl <;> subst c
    · have hr := strict_rank_range0143 hs
      have hcap := rank_top_cap_any0225 hs hr.1 hr.2 rfl htop scopeAfterOddFiveBottom0411
      have hn := (p31_rank_top_scope_exact0411 hs hr.1 hr.2 rfl htop).mp ⟨hp,hcap⟩
      have hmem : firstAxis556Hit2113 ∈ p31OrderedHits0411 := by
        unfold p31OrderedHits0411 p30OrderedHits0411 p29OrderedHits0338 p28OrderedHits0338 p27OrderedHits0338
        simp only [List.mem_append,List.mem_singleton]
        left;left;left;left;left
        unfold p26OrderedHits0258
        repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
      exact hn _ hmem rfl
    · exact no_five_7_8_p31_0450 hp
    · have hh := p31_small_deficit_unsaturated0450 hs htop hp (by decide +kernel)
      have he : deficit 5 9 (9+1)=2*L 5 9 := by decide +kernel
      obtain ⟨s,hs,hL,h|h⟩ := hh <;> omega

#print axioms no_five_odd_bottom_rank_top_p31_0450
end RectangularH3.Backwards107
