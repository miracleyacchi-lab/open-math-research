import RankTopAppend0338
import P26GlobalRankTop0258
import Noncyclic7914CutP260258

namespace RectangularH3.Backwards107

def p27OrderedHits0338 : List Scope :=
  p26OrderedHits0258 ++ [noncyclic7914Hit0258]

theorem p27_cut_list_readback0338 :
    p27OrderedHits0338.foldl afterHit full = scopeAfterNoncyclic79140258 := by
  unfold p27OrderedHits0338
  rw [ordered_cut_fold_append0338,p26_cut_list_readback0258]
  rfl

theorem rank_step_recovery_p27_0338 :
    RankStepRecovery0225 scopeAfterNoncyclic79140258 :=
  rank_step_recovery_after_hit0225 rank_step_recovery_p26_0225 valid_noncyclic7914_0258

theorem p27_rank_top_scope_exact0338 {a b c r : ℕ}
    (hs : Strict a b c) (hr : 0<r) (hE : r<a*b) (hc : expected a b c=r)
    (htop : c=smallRankHigh0225 a b r) :
    (scopeAfterNoncyclic79140258 a b c ∧ Cap scopeAfterNoncyclic79140258 a b c) ↔
      ∀ hit ∈ p27OrderedHits0338, ¬hit a b c := by
  rw [←p27_cut_list_readback0338]
  exact ordered_rank_top_scope_exact0338 hs hr hE hc htop p27OrderedHits0338

def P27AllRankTopInputs0338 : Prop :=
  OrderedRankTopInputs0338 p27OrderedHits0338

/-- Genuine consumption of the P26 result and the 90th Valid.
No prior cut expansion or geometry replay. -/
theorem official_p27_iff_all_rank_tops0338 :
    H3Exact ↔ P27AllRankTopInputs0338 :=
  official_p26_iff_all_rank_tops0258.trans
    (ordered_rank_top_append_iff0338 p26OrderedHits0258 valid_noncyclic7914_0258)

#print axioms p27_cut_list_readback0338
#print axioms rank_step_recovery_p27_0338
#print axioms p27_rank_top_scope_exact0338
#print axioms official_p27_iff_all_rank_tops0338
end RectangularH3.Backwards107
