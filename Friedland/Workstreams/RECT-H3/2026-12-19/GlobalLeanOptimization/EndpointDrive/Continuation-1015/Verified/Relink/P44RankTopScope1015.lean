import P43RankTopScope1015
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1ShortValid1015.olean" ["RectangularH3.Backwards107.generalFirstExcessShortHit1015"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1ShortCut/GeneralS1ShortCutP431015.olean" ["RectangularH3.Backwards107.scopeAfterGeneralFirstExcessShort1015"]
namespace RectangularH3.Backwards107

def p44ActualCutList1015 : List Scope := p43ActualCutList1015 ++ [generalFirstExcessShortHit1015]
theorem p44_scope_exact_fold1015 :
    scopeAfterGeneralFirstExcessShort1015 = p44ActualCutList1015.foldl afterHit full := rfl
theorem p44_scope_no_hit1015 {a b c : Nat} (hp : scopeAfterGeneralFirstExcessShort1015 a b c) :
    ∀ H ∈ p44ActualCutList1015, ¬ H a b c := by
  rw [p44_scope_exact_fold1015] at hp
  exact (all_scope_fold_no_hit1015 p44ActualCutList1015 full hp).2
theorem p44_true_rank_top_scope_iff_no_hit1015 {a b c : ℕ} (hs : Strict a b c)
    (ht : c=smallRankHigh0225 a b (expected a b c)) :
    scopeAfterGeneralFirstExcessShort1015 a b c ↔ ∀ H ∈ p44ActualCutList1015, ¬ H a b c := by
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  have hc : Cap full a b c := rank_top_cap_any0225 hs hr hE rfl ht full
  rw [p44_scope_exact_fold1015, all_scope_fold_iff_full_cap1015 hc]
  exact ⟨And.right, fun h => ⟨trivial,h⟩⟩
theorem p44_direct_rank_top_guard_iff_no_hit1015 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterGeneralFirstExcessShort1015 a b c ↔
      c=smallRankHigh0225 a b (expected a b c) ∧ ∀ H ∈ p44ActualCutList1015, ¬ H a b c := by
  constructor
  · rintro ⟨hp,ht⟩
    exact ⟨ht,(p44_true_rank_top_scope_iff_no_hit1015 hs ht).mp hp⟩
  · rintro ⟨ht,hn⟩
    exact ⟨(p44_true_rank_top_scope_iff_no_hit1015 hs ht).mpr hn,ht⟩
#print axioms p44_scope_exact_fold1015
#print axioms p44_scope_no_hit1015
#print axioms p44_true_rank_top_scope_iff_no_hit1015
#print axioms p44_direct_rank_top_guard_iff_no_hit1015
end RectangularH3.Backwards107
