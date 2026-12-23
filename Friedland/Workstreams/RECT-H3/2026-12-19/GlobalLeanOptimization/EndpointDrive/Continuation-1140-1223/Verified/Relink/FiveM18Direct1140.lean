import FiveM18CutP491140
import FourB9Direct1140
namespace RectangularH3.Backwards107
theorem official_after_fiveM18_iff_direct_rank_tops1140 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFiveM181140 :=
  official_after_four_b9_c15_iff_direct_rank_tops1140.trans
    (scope_rank_top_inputs_after_hit0711 valid_fiveM18_1140)
theorem fiveM18_direct_guard_increment1140 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFiveM181140 a b c ↔
      ScopeRankTopGuard0711 scopeAfterFourB9C151140 a b c ∧ ¬fiveM18Hit1140 a b c :=
  scope_rank_top_guard_after_hit0711 hs
theorem official_after_fiveM18_iff_direct_boxes1140 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFiveM181140) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterFiveM181140 :=
  official_after_fiveM18_iff_direct_rank_tops1140.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterFiveM181140)
#print axioms official_after_fiveM18_iff_direct_rank_tops1140
#print axioms fiveM18_direct_guard_increment1140
#print axioms official_after_fiveM18_iff_direct_boxes1140
end RectangularH3.Backwards107
