import P42ExactCutList1015
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/StrictRankRange0143.olean" ["RectangularH3.strict_rank_range0143._proof_1_1", "RectangularH3.strict_rank_range0143._proof_1_10", "RectangularH3.strict_rank_range0143._proof_1_11", "RectangularH3.strict_rank_range0143._proof_1_12", "RectangularH3.strict_rank_range0143._proof_1_13", "RectangularH3.strict_rank_range0143._proof_1_2", "RectangularH3.strict_rank_range0143._proof_1_3", "RectangularH3.strict_rank_range0143._proof_1_4", "RectangularH3.strict_rank_range0143._proof_1_5", "RectangularH3.strict_rank_range0143._proof_1_6", "RectangularH3.strict_rank_range0143._proof_1_7", "RectangularH3.strict_rank_range0143._proof_1_8", "RectangularH3.strict_rank_range0143._proof_1_9", "RectangularH3.strict_rank_range0143"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/SmallDeficitCanonical0225.olean" ["RectangularH3.Backwards107.rank_top_cap_any0225._proof_1_1", "RectangularH3.Backwards107.rank_top_cap_any0225._proof_1_2", "RectangularH3.Backwards107.rank_top_cap_any0225._proof_1_3"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/Plateau.olean" ["RectangularH3.ceil_eq_iff._proof_1_1", "RectangularH3.ceil_eq_iff._proof_1_2", "RectangularH3.ceil_eq_iff._proof_1_3", "RectangularH3.ceil_eq_iff", "RectangularH3.critical_plateau._proof_1_1", "RectangularH3.critical_plateau._proof_1_2", "RectangularH3.critical_plateau._proof_1_3", "RectangularH3.critical_plateau._proof_1_4", "RectangularH3.critical_plateau._proof_1_5", "RectangularH3.critical_plateau._proof_1_6", "RectangularH3.critical_plateau._proof_1_7", "RectangularH3.critical_plateau"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/SmallDeficitPlateau0143.olean" ["RectangularH3.small_deficit_plateau_interval0143._proof_1_1", "RectangularH3.small_deficit_plateau_interval0143._proof_1_2", "RectangularH3.small_deficit_plateau_interval0143._proof_1_3", "RectangularH3.small_deficit_plateau_interval0143._proof_1_4", "RectangularH3.small_deficit_plateau_interval0143._proof_1_5", "RectangularH3.small_deficit_plateau_interval0143._proof_1_6", "RectangularH3.small_deficit_plateau_interval0143"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/SmallDeficitCanonical0225.olean" ["RectangularH3.Backwards107.rank_top_cap_any0225"]
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-0711/Thin/ScopeRankTopIncrement0711.olean" ["RectangularH3.Backwards107.ScopeRankTopGuard0711"]
namespace RectangularH3.Backwards107

theorem p42_true_rank_top_scope_iff_no_hit1015 {a b c : ℕ} (hs : Strict a b c)
    (ht : c=smallRankHigh0225 a b (expected a b c)) :
    scopeAfterFourFirstExcessShort1015 a b c ↔
      ∀ H ∈ p42ActualCutList1015, ¬ H a b c := by
  obtain ⟨hr,hE⟩ := strict_rank_range0143 hs
  exact p42_scope_iff_full_cap_no_hit1015 (rank_top_cap_any0225 hs hr hE rfl ht full)

theorem p42_direct_rank_top_guard_iff_no_hit1015 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFourFirstExcessShort1015 a b c ↔
      c=smallRankHigh0225 a b (expected a b c) ∧
      ∀ H ∈ p42ActualCutList1015, ¬ H a b c := by
  constructor
  · rintro ⟨hp,ht⟩
    exact ⟨ht,(p42_true_rank_top_scope_iff_no_hit1015 hs ht).mp hp⟩
  · rintro ⟨ht,hn⟩
    exact ⟨(p42_true_rank_top_scope_iff_no_hit1015 hs ht).mpr hn,ht⟩

#print axioms p42_true_rank_top_scope_iff_no_hit1015
#print axioms p42_direct_rank_top_guard_iff_no_hit1015
end RectangularH3.Backwards107
