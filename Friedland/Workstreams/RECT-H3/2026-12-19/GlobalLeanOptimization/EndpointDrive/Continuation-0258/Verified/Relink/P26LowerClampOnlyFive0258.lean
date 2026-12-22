import SmallDeficitLowerClamp0258
import SmallDeficitFiveWindow0258
import SmallDeficitFirstFour0258
import P26RankTopCutList0258

namespace RectangularH3.Backwards107

/-- The possible lower-clamped rank tops on the exact P26 small-deficit
    leaf have only first axis 5. This is not a finiteness assertion in b. -/
theorem p26_top_lower_clamped_only_five0258 {a b c : Nat} (hs : Strict a b c)
    (hSmall : deficit a b c≤3*b)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hLo : smallRankLow0225 a b (expected a b c)=b+1)
    (hp : scopeAfterLowerOddBoundary0225 a b c) : a=5 := by
  have ha := hs.first
  have hf := small_deficit_lower_clamped_first_axes0258 hs hSmall hLo
  by_contra! hn
  have h4 : a=4 := by omega
  subst a
  have hR := strict_rank_range0143 hs
  have hnHit := (p26_rank_top_scope_exact0258 hs hR.1 hR.2 rfl htop).mp
    ⟨hp,rank_top_cap_any0225 hs hR.1 hR.2 rfl htop _⟩
  have hmem : allPencilSpareHit0243 ∈ p26OrderedHits0258 := by
    unfold p26OrderedHits0258
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  exact hnHit _ hmem (small_deficit_four_lower_spare_hit0258 hs hLo)

theorem p26_top_lower_clamped_actual_family0258 {a b c : Nat} (hs : Strict a b c)
    (hSmall : deficit a b c≤3*b)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hLo : smallRankLow0225 a b (expected a b c)=b+1)
    (hp : scopeAfterLowerOddBoundary0225 a b c) : a=5 ∧ 10≤b ∧ c=b+1 := by
  have ha := p26_top_lower_clamped_only_five0258 hs hSmall htop hLo hp
  subst a
  have hc := five_lower_clamp_singleton0258 hs hLo
  refine ⟨rfl,?_,hc⟩
  rw [hc] at hs htop hp
  have hR := strict_rank_range0143 hs
  have hn := (p26_rank_top_scope_exact0258 hs hR.1 hR.2 rfl htop).mp
    ⟨hp,rank_top_cap_any0225 hs hR.1 hR.2 rfl htop _⟩
  have hA : firstAxis556Hit2113 ∈ p26OrderedHits0258 := by
    unfold p26OrderedHits0258
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  have hM : allBoundaryMatchingHit0702 ∈ p26OrderedHits0258 := by
    unfold p26OrderedHits0258
    repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem
  by_contra! h
  have hb := hs.ordered₁
  have hB : b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
  rcases hB with rfl|rfl|rfl|rfl|rfl
  · exact hn _ hA rfl
  all_goals
    apply hn _ hM
    left
    unfold Boundary.Matching.Gate Boundary.Matching.maxOwners L
    decide +kernel

#print axioms p26_top_lower_clamped_only_five0258
#print axioms p26_top_lower_clamped_actual_family0258
end RectangularH3.Backwards107
