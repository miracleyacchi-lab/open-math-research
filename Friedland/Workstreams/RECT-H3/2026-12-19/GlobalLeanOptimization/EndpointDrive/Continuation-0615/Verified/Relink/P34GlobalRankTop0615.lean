import P33GlobalRankTop0534
import G9FullCutP330615

namespace RectangularH3.Backwards107

def p34OrderedHits0615 : List Scope :=
  p33OrderedHits0534 ++ [thirdG9FullRankTopHit0615]

theorem p34_cut_list_readback0615 :
    p34OrderedHits0615.foldl afterHit full = scopeAfterG9FullRankTop0615 := by
  unfold p34OrderedHits0615
  rw [ordered_cut_fold_append0338,p33_cut_list_readback0534]
  rfl

theorem rank_step_recovery_p34_0615 :
    RankStepRecovery0225 scopeAfterG9FullRankTop0615 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p33_0534 valid_third_g9_full_rank_top0615

theorem p34_rank_top_scope_exact0615 {a b c r : ℕ}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) :
    (scopeAfterG9FullRankTop0615 a b c ∧ Cap scopeAfterG9FullRankTop0615 a b c) ↔
      ∀ hit ∈ p34OrderedHits0615, ¬hit a b c := by
  rw [←p34_cut_list_readback0615]
  exact ordered_rank_top_scope_exact0338 hs hr hE hc htop p34OrderedHits0615

def P34AllRankTopInputs0615 : Prop :=
  OrderedRankTopInputs0338 p34OrderedHits0615

theorem official_p34_iff_all_rank_tops0615 :
    H3Exact ↔ P34AllRankTopInputs0615 :=
  official_p33_iff_all_rank_tops0534.trans
    (ordered_rank_top_append_iff0338 p33OrderedHits0534 valid_third_g9_full_rank_top0615)

theorem p34_hit_count0615 : p34OrderedHits0615.length=97 := by rfl

#print axioms p34_cut_list_readback0615
#print axioms rank_step_recovery_p34_0615
#print axioms p34_rank_top_scope_exact0615
#print axioms official_p34_iff_all_rank_tops0615
theorem official_p34_iff_rank_top_leaves0615 :
    H3Exact ↔ OrderedRankTopLeafInputs0411 p34OrderedHits0615 :=
  official_p34_iff_all_rank_tops0615.trans (ordered_rank_tops_iff_rank_top_leaves0411 _)
#print axioms official_p34_iff_rank_top_leaves0615
#print axioms p34_hit_count0615
end RectangularH3.Backwards107
