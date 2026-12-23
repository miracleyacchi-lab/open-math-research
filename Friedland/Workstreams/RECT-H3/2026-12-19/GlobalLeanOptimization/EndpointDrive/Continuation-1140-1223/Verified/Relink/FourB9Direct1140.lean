import FourB9CutP481140
import BalancedExactDirect1140
namespace RectangularH3.Backwards107
theorem official_after_four_b9_c15_iff_direct_rank_tops1140 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFourB9C151140 :=
  official_after_balanced_exact_iff_direct_rank_tops1140.trans
    (scope_rank_top_inputs_after_hit0711 valid_four_b9_c15_multirow1059)
theorem four_b9_c15_direct_guard_increment1140 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFourB9C151140 a b c ↔
      ScopeRankTopGuard0711 scopeAfterBalancedExact1140 a b c ∧ ¬fourB9C15MultirowHit1059 a b c :=
  scope_rank_top_guard_after_hit0711 hs
theorem official_after_four_b9_c15_iff_direct_boxes1140 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFourB9C151140) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterFourB9C151140 :=
  official_after_four_b9_c15_iff_direct_rank_tops1140.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterFourB9C151140)
#print axioms official_after_four_b9_c15_iff_direct_rank_tops1140
#print axioms four_b9_c15_direct_guard_increment1140
#print axioms official_after_four_b9_c15_iff_direct_boxes1140
end RectangularH3.Backwards107
