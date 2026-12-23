import FiveS1CutP401015
import FourS1Direct0933
namespace RectangularH3.Backwards107
theorem official_after_five_first_excess_iff_direct_rank_tops1015 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFiveFirstExcess1015 :=
  official_after_four_first_excess_iff_direct_rank_tops0933.trans
    (scope_rank_top_inputs_after_hit0711 valid_five_first_excess1015)
theorem five_first_excess_direct_guard_increment1015 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFiveFirstExcess1015 a b c ↔
      ScopeRankTopGuard0711 scopeAfterFourFirstExcess0933 a b c ∧ ¬fiveFirstExcessHit1015 a b c :=
  scope_rank_top_guard_after_hit0711 hs
theorem official_after_five_first_excess_iff_direct_boxes1015 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFiveFirstExcess1015) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterFiveFirstExcess1015 :=
  official_after_five_first_excess_iff_direct_rank_tops1015.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterFiveFirstExcess1015)
#print axioms official_after_five_first_excess_iff_direct_rank_tops1015
#print axioms five_first_excess_direct_guard_increment1015
#print axioms official_after_five_first_excess_iff_direct_boxes1015
end RectangularH3.Backwards107
