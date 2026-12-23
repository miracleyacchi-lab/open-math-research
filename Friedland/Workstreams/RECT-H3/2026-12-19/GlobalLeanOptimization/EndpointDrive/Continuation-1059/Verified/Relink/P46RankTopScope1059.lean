import P45RankTopScope1059
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-early-1059/BalancedAll1059.olean" ["RectangularH3.Backwards107.balancedVariableHit1059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedCut/BalancedCutP451059.olean" ["RectangularH3.Backwards107.scopeAfterBalancedVariable1059"]
namespace RectangularH3.Backwards107

def p46ActualCutList1059 : List Scope := p45ActualCutList1059 ++ [balancedVariableHit1059]
theorem p46_scope_exact_fold1059 :
    scopeAfterBalancedVariable1059 = p46ActualCutList1059.foldl afterHit full := rfl
theorem p46_scope_no_hit1059 {a b c : Nat} (hp : scopeAfterBalancedVariable1059 a b c) :
    ∀ H ∈ p46ActualCutList1059, ¬ H a b c := by
  rw [p46_scope_exact_fold1059] at hp
  exact (all_scope_fold_no_hit1015 p46ActualCutList1059 full hp).2
theorem p46_true_rank_top_scope_iff_no_hit1059 {a b c : ℕ} (hs : Strict a b c)
    (ht : c=smallRankHigh0225 a b (expected a b c)) :
    scopeAfterBalancedVariable1059 a b c ↔ ∀ H ∈ p46ActualCutList1059, ¬ H a b c := by
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  have hc : Cap full a b c := rank_top_cap_any0225 hs hr hE rfl ht full
  rw [p46_scope_exact_fold1059, all_scope_fold_iff_full_cap1015 hc]
  exact ⟨And.right, fun h => ⟨trivial,h⟩⟩
theorem p46_direct_rank_top_guard_iff_no_hit1059 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterBalancedVariable1059 a b c ↔
      c=smallRankHigh0225 a b (expected a b c) ∧ ∀ H ∈ p46ActualCutList1059, ¬ H a b c := by
  constructor
  · rintro ⟨hp,ht⟩
    exact ⟨ht,(p46_true_rank_top_scope_iff_no_hit1059 hs ht).mp hp⟩
  · rintro ⟨ht,hn⟩
    exact ⟨(p46_true_rank_top_scope_iff_no_hit1059 hs ht).mpr hn,ht⟩
theorem p46_no_first_excess1059 {a b c : ℕ} (hp : scopeAfterBalancedVariable1059 a b c) : deficit a b c ≠ L a b + 1 := by
  have hn := p46_scope_no_hit1059 hp generalFirstExcessAllHit1059
    (by simp [p46ActualCutList1059,p45ActualCutList1059])
  exact hn
#print axioms p46_no_first_excess1059
#print axioms p46_scope_exact_fold1059
#print axioms p46_scope_no_hit1059
#print axioms p46_true_rank_top_scope_iff_no_hit1059
#print axioms p46_direct_rank_top_guard_iff_no_hit1059
end RectangularH3.Backwards107
