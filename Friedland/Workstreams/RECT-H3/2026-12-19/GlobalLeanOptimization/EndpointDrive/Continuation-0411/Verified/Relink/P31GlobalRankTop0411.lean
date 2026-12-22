import P30GlobalRankTop0411
import OddFiveCutP300411

namespace RectangularH3.Backwards107

def p31OrderedHits0411 : List Scope :=
  p30OrderedHits0411 ++ [fiveBottomOddHit0411]

theorem p31_cut_list_readback0411 :
    p31OrderedHits0411.foldl afterHit full = scopeAfterOddFiveBottom0411 := by
  unfold p31OrderedHits0411
  rw [ordered_cut_fold_append0338,p30_cut_list_readback0411]
  rfl

theorem rank_step_recovery_p31_0411 :
    RankStepRecovery0225 scopeAfterOddFiveBottom0411 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p30_0411 valid_five_bottom_odd0411

theorem p31_rank_top_scope_exact0411 {a b c r : ℕ}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) :
    (scopeAfterOddFiveBottom0411 a b c ∧ Cap scopeAfterOddFiveBottom0411 a b c) ↔
      ∀ hit ∈ p31OrderedHits0411, ¬hit a b c := by
  rw [←p31_cut_list_readback0411]
  exact ordered_rank_top_scope_exact0338 hs hr hE hc htop p31OrderedHits0411

def P31AllRankTopInputs0411 : Prop :=
  OrderedRankTopInputs0338 p31OrderedHits0411

theorem official_p31_iff_all_rank_tops0411 :
    H3Exact ↔ P31AllRankTopInputs0411 :=
  official_p30_iff_all_rank_tops0411.trans
    (ordered_rank_top_append_iff0338 p30OrderedHits0411 valid_five_bottom_odd0411)

theorem p31_hit_count0411 : p31OrderedHits0411.length=94 := by rfl

#print axioms p31_cut_list_readback0411
#print axioms rank_step_recovery_p31_0411
#print axioms p31_rank_top_scope_exact0411
#print axioms official_p31_iff_all_rank_tops0411
theorem official_p31_iff_rank_top_leaves0411 :
    H3Exact ↔ OrderedRankTopLeafInputs0411 p31OrderedHits0411 :=
  official_p31_iff_all_rank_tops0411.trans (ordered_rank_tops_iff_rank_top_leaves0411 _)
#print axioms official_p31_iff_rank_top_leaves0411
#print axioms p31_hit_count0411
end RectangularH3.Backwards107
