import P27GlobalRankTop0338
import CyclicShiftCutP270338

namespace RectangularH3.Backwards107

def p28OrderedHits0338 : List Scope :=
  p27OrderedHits0338 ++ [cyclicShiftNativeHit0338]

theorem p28_cut_list_readback0338 :
    p28OrderedHits0338.foldl afterHit full = scopeAfterCyclicShift0338 := by
  unfold p28OrderedHits0338
  rw [ordered_cut_fold_append0338,p27_cut_list_readback0338]
  rfl

theorem rank_step_recovery_p28_0338 :
    RankStepRecovery0225 scopeAfterCyclicShift0338 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p27_0338 valid_cyclic_shift_native0338

theorem p28_rank_top_scope_exact0338 {a b c r : ℕ}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) :
    (scopeAfterCyclicShift0338 a b c ∧ Cap scopeAfterCyclicShift0338 a b c) ↔
      ∀ hit ∈ p28OrderedHits0338, ¬hit a b c := by
  rw [←p28_cut_list_readback0338]
  exact ordered_rank_top_scope_exact0338 hs hr hE hc htop p28OrderedHits0338

def P28AllRankTopInputs0338 : Prop :=
  OrderedRankTopInputs0338 p28OrderedHits0338

theorem official_p28_iff_all_rank_tops0338 :
    H3Exact ↔ P28AllRankTopInputs0338 :=
  official_p27_iff_all_rank_tops0338.trans
    (ordered_rank_top_append_iff0338 p27OrderedHits0338 valid_cyclic_shift_native0338)

theorem p28_hit_count0338 : p28OrderedHits0338.length=91 := by rfl

#print axioms p28_cut_list_readback0338
#print axioms rank_step_recovery_p28_0338
#print axioms p28_rank_top_scope_exact0338
#print axioms official_p28_iff_all_rank_tops0338
#print axioms p28_hit_count0338
end RectangularH3.Backwards107
