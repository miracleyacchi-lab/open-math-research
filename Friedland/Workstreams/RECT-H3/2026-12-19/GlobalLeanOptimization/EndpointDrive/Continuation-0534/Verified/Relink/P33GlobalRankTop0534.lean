import P32GlobalRankTop0450
import GapTwoCutP320534

namespace RectangularH3.Backwards107

def p33OrderedHits0534 : List Scope :=
  p32OrderedHits0450 ++ [fiveGapTwoOddHit0534]

theorem p33_cut_list_readback0534 :
    p33OrderedHits0534.foldl afterHit full = scopeAfterGapTwoOdd0534 := by
  unfold p33OrderedHits0534
  rw [ordered_cut_fold_append0338,p32_cut_list_readback0450]
  rfl

theorem rank_step_recovery_p33_0534 :
    RankStepRecovery0225 scopeAfterGapTwoOdd0534 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p32_0450 valid_five_gap_two_odd0534

theorem p33_rank_top_scope_exact0534 {a b c r : ℕ}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) :
    (scopeAfterGapTwoOdd0534 a b c ∧ Cap scopeAfterGapTwoOdd0534 a b c) ↔
      ∀ hit ∈ p33OrderedHits0534, ¬hit a b c := by
  rw [←p33_cut_list_readback0534]
  exact ordered_rank_top_scope_exact0338 hs hr hE hc htop p33OrderedHits0534

def P33AllRankTopInputs0534 : Prop :=
  OrderedRankTopInputs0338 p33OrderedHits0534

theorem official_p33_iff_all_rank_tops0534 :
    H3Exact ↔ P33AllRankTopInputs0534 :=
  official_p32_iff_all_rank_tops0450.trans
    (ordered_rank_top_append_iff0338 p32OrderedHits0450 valid_five_gap_two_odd0534)

theorem p33_hit_count0534 : p33OrderedHits0534.length=96 := by rfl

#print axioms p33_cut_list_readback0534
#print axioms rank_step_recovery_p33_0534
#print axioms p33_rank_top_scope_exact0534
#print axioms official_p33_iff_all_rank_tops0534
theorem official_p33_iff_rank_top_leaves0534 :
    H3Exact ↔ OrderedRankTopLeafInputs0411 p33OrderedHits0534 :=
  official_p33_iff_all_rank_tops0534.trans (ordered_rank_tops_iff_rank_top_leaves0411 _)
#print axioms official_p33_iff_rank_top_leaves0534
#print axioms p33_hit_count0534
end RectangularH3.Backwards107
