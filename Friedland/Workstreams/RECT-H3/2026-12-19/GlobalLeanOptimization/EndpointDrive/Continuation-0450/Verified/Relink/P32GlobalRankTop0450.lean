import P31GlobalRankTop0411
import EvenFiveCutP310450

namespace RectangularH3.Backwards107

def p32OrderedHits0450 : List Scope :=
  p31OrderedHits0411 ++ [fiveBottomEvenHit0411]

theorem p32_cut_list_readback0450 :
    p32OrderedHits0450.foldl afterHit full = scopeAfterEvenFiveBottom0450 := by
  unfold p32OrderedHits0450
  rw [ordered_cut_fold_append0338,p31_cut_list_readback0411]
  rfl

theorem rank_step_recovery_p32_0450 :
    RankStepRecovery0225 scopeAfterEvenFiveBottom0450 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p31_0411 valid_five_bottom_even0411

theorem p32_rank_top_scope_exact0450 {a b c r : ℕ}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) :
    (scopeAfterEvenFiveBottom0450 a b c ∧ Cap scopeAfterEvenFiveBottom0450 a b c) ↔
      ∀ hit ∈ p32OrderedHits0450, ¬hit a b c := by
  rw [←p32_cut_list_readback0450]
  exact ordered_rank_top_scope_exact0338 hs hr hE hc htop p32OrderedHits0450

def P32AllRankTopInputs0450 : Prop :=
  OrderedRankTopInputs0338 p32OrderedHits0450

theorem official_p32_iff_all_rank_tops0450 :
    H3Exact ↔ P32AllRankTopInputs0450 :=
  official_p31_iff_all_rank_tops0411.trans
    (ordered_rank_top_append_iff0338 p31OrderedHits0411 valid_five_bottom_even0411)

theorem p32_hit_count0450 : p32OrderedHits0450.length=95 := by rfl

#print axioms p32_cut_list_readback0450
#print axioms rank_step_recovery_p32_0450
#print axioms p32_rank_top_scope_exact0450
#print axioms official_p32_iff_all_rank_tops0450
theorem official_p32_iff_rank_top_leaves0450 :
    H3Exact ↔ OrderedRankTopLeafInputs0411 p32OrderedHits0450 :=
  official_p32_iff_all_rank_tops0450.trans (ordered_rank_tops_iff_rank_top_leaves0411 _)
#print axioms official_p32_iff_rank_top_leaves0450
#print axioms p32_hit_count0450
end RectangularH3.Backwards107
