import P44RankTopScope1015

namespace RectangularH3.Backwards107

theorem four_9_15_true_top1059 :
    Strict 4 9 15 ∧ expected 4 9 15=21 ∧ deficit 4 9 15=L 4 9+4 ∧
    15=smallRankHigh0225 4 9 (expected 4 9 15) ∧ ∀ P : Scope, Cap P 4 9 15 := by
  have hs : Strict 4 9 15 := ⟨by decide,by decide,by decide,by decide⟩
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  have htop : 15=smallRankHigh0225 4 9 (expected 4 9 15) := by decide +kernel
  exact ⟨hs,by decide +kernel,by decide +kernel,htop,rank_top_cap_any0225 hs hr hE rfl htop⟩

theorem four_9_17_true_top1059 :
    Strict 4 9 17 ∧ expected 4 9 17=22 ∧ deficit 4 9 17=L 4 9+3 ∧
    17=smallRankHigh0225 4 9 (expected 4 9 17) ∧ ∀ P : Scope, Cap P 4 9 17 := by
  have hs : Strict 4 9 17 := ⟨by decide,by decide,by decide,by decide⟩
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  have htop : 17=smallRankHigh0225 4 9 (expected 4 9 17) := by decide +kernel
  exact ⟨hs,by decide +kernel,by decide +kernel,htop,rank_top_cap_any0225 hs hr hE rfl htop⟩

#print axioms four_9_15_true_top1059
#print axioms four_9_17_true_top1059
end RectangularH3.Backwards107
