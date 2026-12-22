import P29GlobalRankTop0338
import GroupedShiftCutP290411
import OrderedRankTopPartition0411

namespace RectangularH3.Backwards107

def p30OrderedHits0411 : List Scope :=
  p29OrderedHits0338 ++ [activeGroupedHit0411]

theorem p30_cut_list_readback0411 :
    p30OrderedHits0411.foldl afterHit full = scopeAfterGroupedShift0411 := by
  unfold p30OrderedHits0411
  rw [ordered_cut_fold_append0338,p29_cut_list_readback0338]
  rfl

theorem rank_step_recovery_p30_0411 :
    RankStepRecovery0225 scopeAfterGroupedShift0411 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p29_0338 valid_active_grouped0411

theorem p30_rank_top_scope_exact0411 {a b c r : ℕ}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) :
    (scopeAfterGroupedShift0411 a b c ∧ Cap scopeAfterGroupedShift0411 a b c) ↔
      ∀ hit ∈ p30OrderedHits0411, ¬hit a b c := by
  rw [←p30_cut_list_readback0411]
  exact ordered_rank_top_scope_exact0338 hs hr hE hc htop p30OrderedHits0411

def P30AllRankTopInputs0411 : Prop :=
  OrderedRankTopInputs0338 p30OrderedHits0411

theorem official_p30_iff_all_rank_tops0411 :
    H3Exact ↔ P30AllRankTopInputs0411 :=
  official_p29_iff_all_rank_tops0338.trans
    (ordered_rank_top_append_iff0338 p29OrderedHits0338 valid_active_grouped0411)

theorem p30_hit_count0411 : p30OrderedHits0411.length=93 := by rfl

#print axioms p30_cut_list_readback0411
#print axioms rank_step_recovery_p30_0411
#print axioms p30_rank_top_scope_exact0411
#print axioms official_p30_iff_all_rank_tops0411
theorem official_p30_iff_rank_top_leaves0411 :
    H3Exact ↔ OrderedRankTopLeafInputs0411 p30OrderedHits0411 :=
  official_p30_iff_all_rank_tops0411.trans (ordered_rank_tops_iff_rank_top_leaves0411 _)
#print axioms official_p30_iff_rank_top_leaves0411
#print axioms p30_hit_count0411
end RectangularH3.Backwards107
