import P48RankTopScope1140
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r7/FourB9Valid1059.olean" ["RectangularH3.Backwards107.fourB9C15MultirowHit1059"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-1140/FourB9Cut/FourB9CutP481140.olean" ["RectangularH3.Backwards107.scopeAfterFourB9C151140"]
namespace RectangularH3.Backwards107

def p49ActualCutList1140 : List Scope := p48ActualCutList1140 ++ [fourB9C15MultirowHit1059]
theorem p49_scope_exact_fold1140 :
    scopeAfterFourB9C151140 = p49ActualCutList1140.foldl afterHit full := rfl
theorem p49_scope_no_hit1140 {a b c : Nat} (hp : scopeAfterFourB9C151140 a b c) :
    ∀ H ∈ p49ActualCutList1140, ¬ H a b c := by
  rw [p49_scope_exact_fold1140] at hp
  exact (all_scope_fold_no_hit1015 p49ActualCutList1140 full hp).2
theorem p49_true_rank_top_scope_iff_no_hit1140 {a b c : ℕ} (hs : Strict a b c)
    (ht : c=smallRankHigh0225 a b (expected a b c)) :
    scopeAfterFourB9C151140 a b c ↔ ∀ H ∈ p49ActualCutList1140, ¬ H a b c := by
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  have hc : Cap full a b c := rank_top_cap_any0225 hs hr hE rfl ht full
  rw [p49_scope_exact_fold1140, all_scope_fold_iff_full_cap1015 hc]
  exact ⟨And.right, fun h => ⟨trivial,h⟩⟩
theorem p49_direct_rank_top_guard_iff_no_hit1140 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFourB9C151140 a b c ↔
      c=smallRankHigh0225 a b (expected a b c) ∧ ∀ H ∈ p49ActualCutList1140, ¬ H a b c := by
  constructor
  · rintro ⟨hp,ht⟩
    exact ⟨ht,(p49_true_rank_top_scope_iff_no_hit1140 hs ht).mp hp⟩
  · rintro ⟨ht,hn⟩
    exact ⟨(p49_true_rank_top_scope_iff_no_hit1140 hs ht).mpr hn,ht⟩
theorem p49_no_first_excess1140 {a b c : ℕ} (hp : scopeAfterFourB9C151140 a b c) : deficit a b c ≠ L a b + 1 := by
  have hn := p49_scope_no_hit1140 hp generalFirstExcessAllHit1059
    (by simp [p49ActualCutList1140,p48ActualCutList1140,p47ActualCutList1059,p46ActualCutList1059,p45ActualCutList1059])
  exact hn
#print axioms p49_no_first_excess1140
#print axioms p49_scope_exact_fold1140
#print axioms p49_scope_no_hit1140
#print axioms p49_true_rank_top_scope_iff_no_hit1140
#print axioms p49_direct_rank_top_guard_iff_no_hit1140
end RectangularH3.Backwards107
