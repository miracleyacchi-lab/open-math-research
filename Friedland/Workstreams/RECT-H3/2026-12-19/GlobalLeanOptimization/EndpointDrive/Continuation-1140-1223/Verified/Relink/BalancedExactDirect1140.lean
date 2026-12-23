import BalancedExactCutP471140
import Five510Direct1059
namespace RectangularH3.Backwards107
theorem official_after_balanced_exact_iff_direct_rank_tops1140 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterBalancedExact1140 :=
  official_after_five510_iff_direct_rank_tops1059.trans
    (scope_rank_top_inputs_after_hit0711 valid_balanced_exact1140)
theorem balanced_exact_direct_guard_increment1140 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterBalancedExact1140 a b c ↔
      ScopeRankTopGuard0711 scopeAfterFive5101059 a b c ∧ ¬balancedExactHit1140 a b c :=
  scope_rank_top_guard_after_hit0711 hs
theorem official_after_balanced_exact_iff_direct_boxes1140 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterBalancedExact1140) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterBalancedExact1140 :=
  official_after_balanced_exact_iff_direct_rank_tops1140.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterBalancedExact1140)
#print axioms official_after_balanced_exact_iff_direct_rank_tops1140
#print axioms balanced_exact_direct_guard_increment1140
#print axioms official_after_balanced_exact_iff_direct_boxes1140
end RectangularH3.Backwards107
