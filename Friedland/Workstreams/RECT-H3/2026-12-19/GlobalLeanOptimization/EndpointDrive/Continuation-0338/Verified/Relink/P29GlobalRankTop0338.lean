import P28GlobalRankTop0338
import ActiveShiftCutP280338

namespace RectangularH3.Backwards107

def p29OrderedHits0338 : List Scope :=
  p28OrderedHits0338 ++ [activePermutationHit0338]

theorem p29_cut_list_readback0338 :
    p29OrderedHits0338.foldl afterHit full = scopeAfterActiveShift0338 := by
  unfold p29OrderedHits0338
  rw [ordered_cut_fold_append0338,p28_cut_list_readback0338]
  rfl

theorem rank_step_recovery_p29_0338 :
    RankStepRecovery0225 scopeAfterActiveShift0338 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p28_0338 valid_active_permutation0338

theorem p29_rank_top_scope_exact0338 {a b c r : ℕ}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) :
    (scopeAfterActiveShift0338 a b c ∧ Cap scopeAfterActiveShift0338 a b c) ↔
      ∀ hit ∈ p29OrderedHits0338, ¬hit a b c := by
  rw [←p29_cut_list_readback0338]
  exact ordered_rank_top_scope_exact0338 hs hr hE hc htop p29OrderedHits0338

def P29AllRankTopInputs0338 : Prop :=
  OrderedRankTopInputs0338 p29OrderedHits0338

theorem official_p29_iff_all_rank_tops0338 :
    H3Exact ↔ P29AllRankTopInputs0338 :=
  official_p28_iff_all_rank_tops0338.trans
    (ordered_rank_top_append_iff0338 p28OrderedHits0338 valid_active_permutation0338)

theorem p29_hit_count0338 : p29OrderedHits0338.length=92 := by rfl

#print axioms p29_cut_list_readback0338
#print axioms rank_step_recovery_p29_0338
#print axioms p29_rank_top_scope_exact0338
#print axioms official_p29_iff_all_rank_tops0338
#print axioms p29_hit_count0338
end RectangularH3.Backwards107
