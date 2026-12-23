import P47RankTopScope1059
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-early-1140-1223/BalancedExact1140.olean" ["RectangularH3.Backwards107.balancedExactHit1140"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactCut/BalancedExactCutP471140.olean" ["RectangularH3.Backwards107.scopeAfterBalancedExact1140"]
namespace RectangularH3.Backwards107

def p48ActualCutList1140 : List Scope := p47ActualCutList1059 ++ [balancedExactHit1140]
theorem p48_scope_exact_fold1140 :
    scopeAfterBalancedExact1140 = p48ActualCutList1140.foldl afterHit full := rfl
theorem p48_scope_no_hit1140 {a b c : Nat} (hp : scopeAfterBalancedExact1140 a b c) :
    ∀ H ∈ p48ActualCutList1140, ¬ H a b c := by
  rw [p48_scope_exact_fold1140] at hp
  exact (all_scope_fold_no_hit1015 p48ActualCutList1140 full hp).2
theorem p48_true_rank_top_scope_iff_no_hit1140 {a b c : ℕ} (hs : Strict a b c)
    (ht : c=smallRankHigh0225 a b (expected a b c)) :
    scopeAfterBalancedExact1140 a b c ↔ ∀ H ∈ p48ActualCutList1140, ¬ H a b c := by
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  have hc : Cap full a b c := rank_top_cap_any0225 hs hr hE rfl ht full
  rw [p48_scope_exact_fold1140, all_scope_fold_iff_full_cap1015 hc]
  exact ⟨And.right, fun h => ⟨trivial,h⟩⟩
theorem p48_direct_rank_top_guard_iff_no_hit1140 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterBalancedExact1140 a b c ↔
      c=smallRankHigh0225 a b (expected a b c) ∧ ∀ H ∈ p48ActualCutList1140, ¬ H a b c := by
  constructor
  · rintro ⟨hp,ht⟩
    exact ⟨ht,(p48_true_rank_top_scope_iff_no_hit1140 hs ht).mp hp⟩
  · rintro ⟨ht,hn⟩
    exact ⟨(p48_true_rank_top_scope_iff_no_hit1140 hs ht).mpr hn,ht⟩
theorem p48_no_first_excess1140 {a b c : ℕ} (hp : scopeAfterBalancedExact1140 a b c) : deficit a b c ≠ L a b + 1 := by
  have hn := p48_scope_no_hit1140 hp generalFirstExcessAllHit1059
    (by simp [p48ActualCutList1140,p47ActualCutList1059,p46ActualCutList1059,p45ActualCutList1059])
  exact hn
#print axioms p48_no_first_excess1140
#print axioms p48_scope_exact_fold1140
#print axioms p48_scope_no_hit1140
#print axioms p48_true_rank_top_scope_iff_no_hit1140
#print axioms p48_direct_rank_top_guard_iff_no_hit1140
end RectangularH3.Backwards107
