import Five510CutP461059
import BalancedDirect1059
namespace RectangularH3.Backwards107
theorem official_after_five510_iff_direct_rank_tops1059 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFive5101059 :=
  official_after_balanced_variable_iff_direct_rank_tops1059.trans
    (scope_rank_top_inputs_after_hit0711 valid_five510_1059)
theorem five510_direct_guard_increment1059 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFive5101059 a b c ↔
      ScopeRankTopGuard0711 scopeAfterBalancedVariable1059 a b c ∧ ¬five510Hit1059 a b c :=
  scope_rank_top_guard_after_hit0711 hs
theorem official_after_five510_iff_direct_boxes1059 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFive5101059) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterFive5101059 :=
  official_after_five510_iff_direct_rank_tops1059.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterFive5101059)
#print axioms official_after_five510_iff_direct_rank_tops1059
#print axioms five510_direct_guard_increment1059
#print axioms official_after_five510_iff_direct_boxes1059
end RectangularH3.Backwards107
