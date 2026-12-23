import P46RankTopScope1059
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510Valid1059.olean" ["RectangularH3.Backwards107.five510Hit1059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1059/Five510Cut/Five510CutP461059.olean" ["RectangularH3.Backwards107.scopeAfterFive5101059"]
namespace RectangularH3.Backwards107

def p47ActualCutList1059 : List Scope := p46ActualCutList1059 ++ [five510Hit1059]
theorem p47_scope_exact_fold1059 :
    scopeAfterFive5101059 = p47ActualCutList1059.foldl afterHit full := rfl
theorem p47_scope_no_hit1059 {a b c : Nat} (hp : scopeAfterFive5101059 a b c) :
    ∀ H ∈ p47ActualCutList1059, ¬ H a b c := by
  rw [p47_scope_exact_fold1059] at hp
  exact (all_scope_fold_no_hit1015 p47ActualCutList1059 full hp).2
theorem p47_true_rank_top_scope_iff_no_hit1059 {a b c : ℕ} (hs : Strict a b c)
    (ht : c=smallRankHigh0225 a b (expected a b c)) :
    scopeAfterFive5101059 a b c ↔ ∀ H ∈ p47ActualCutList1059, ¬ H a b c := by
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  have hc : Cap full a b c := rank_top_cap_any0225 hs hr hE rfl ht full
  rw [p47_scope_exact_fold1059, all_scope_fold_iff_full_cap1015 hc]
  exact ⟨And.right, fun h => ⟨trivial,h⟩⟩
theorem p47_direct_rank_top_guard_iff_no_hit1059 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFive5101059 a b c ↔
      c=smallRankHigh0225 a b (expected a b c) ∧ ∀ H ∈ p47ActualCutList1059, ¬ H a b c := by
  constructor
  · rintro ⟨hp,ht⟩
    exact ⟨ht,(p47_true_rank_top_scope_iff_no_hit1059 hs ht).mp hp⟩
  · rintro ⟨ht,hn⟩
    exact ⟨(p47_true_rank_top_scope_iff_no_hit1059 hs ht).mpr hn,ht⟩
theorem p47_no_first_excess1059 {a b c : ℕ} (hp : scopeAfterFive5101059 a b c) : deficit a b c ≠ L a b + 1 := by
  have hn := p47_scope_no_hit1059 hp generalFirstExcessAllHit1059
    (by simp [p47ActualCutList1059,p46ActualCutList1059,p45ActualCutList1059])
  exact hn
#print axioms p47_no_first_excess1059
#print axioms p47_scope_exact_fold1059
#print axioms p47_scope_no_hit1059
#print axioms p47_true_rank_top_scope_iff_no_hit1059
#print axioms p47_direct_rank_top_guard_iff_no_hit1059
end RectangularH3.Backwards107
