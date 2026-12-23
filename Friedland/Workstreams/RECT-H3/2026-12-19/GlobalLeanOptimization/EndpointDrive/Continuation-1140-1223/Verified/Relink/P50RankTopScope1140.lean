import P49RankTopScope1140
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-small-1140/Stage/FiveM18Valid1140.olean" ["RectangularH3.Backwards107.fiveM18Hit1140"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1140/FiveM18Cut/FiveM18CutP491140.olean" ["RectangularH3.Backwards107.scopeAfterFiveM181140"]
namespace RectangularH3.Backwards107

def p50ActualCutList1140 : List Scope := p49ActualCutList1140 ++ [fiveM18Hit1140]
theorem p50_scope_exact_fold1140 :
    scopeAfterFiveM181140 = p50ActualCutList1140.foldl afterHit full := rfl
theorem p50_scope_no_hit1140 {a b c : Nat} (hp : scopeAfterFiveM181140 a b c) :
    ∀ H ∈ p50ActualCutList1140, ¬ H a b c := by
  rw [p50_scope_exact_fold1140] at hp
  exact (all_scope_fold_no_hit1015 p50ActualCutList1140 full hp).2
theorem p50_true_rank_top_scope_iff_no_hit1140 {a b c : ℕ} (hs : Strict a b c)
    (ht : c=smallRankHigh0225 a b (expected a b c)) :
    scopeAfterFiveM181140 a b c ↔ ∀ H ∈ p50ActualCutList1140, ¬ H a b c := by
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  have hc : Cap full a b c := rank_top_cap_any0225 hs hr hE rfl ht full
  rw [p50_scope_exact_fold1140, all_scope_fold_iff_full_cap1015 hc]
  exact ⟨And.right, fun h => ⟨trivial,h⟩⟩
theorem p50_direct_rank_top_guard_iff_no_hit1140 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFiveM181140 a b c ↔
      c=smallRankHigh0225 a b (expected a b c) ∧ ∀ H ∈ p50ActualCutList1140, ¬ H a b c := by
  constructor
  · rintro ⟨hp,ht⟩
    exact ⟨ht,(p50_true_rank_top_scope_iff_no_hit1140 hs ht).mp hp⟩
  · rintro ⟨ht,hn⟩
    exact ⟨(p50_true_rank_top_scope_iff_no_hit1140 hs ht).mpr hn,ht⟩
theorem p50_no_first_excess1140 {a b c : ℕ} (hp : scopeAfterFiveM181140 a b c) : deficit a b c ≠ L a b + 1 := by
  have hn := p50_scope_no_hit1140 hp generalFirstExcessAllHit1059
    (by simp [p50ActualCutList1140,p49ActualCutList1140,p48ActualCutList1140,p47ActualCutList1059,p46ActualCutList1059,p45ActualCutList1059])
  exact hn
#print axioms p50_no_first_excess1140
#print axioms p50_scope_exact_fold1140
#print axioms p50_scope_no_hit1140
#print axioms p50_true_rank_top_scope_iff_no_hit1140
#print axioms p50_direct_rank_top_guard_iff_no_hit1140
end RectangularH3.Backwards107
