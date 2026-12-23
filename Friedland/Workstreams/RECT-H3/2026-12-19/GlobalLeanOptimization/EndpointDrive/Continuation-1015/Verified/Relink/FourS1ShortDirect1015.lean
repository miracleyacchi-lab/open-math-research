import FourS1ShortCutP411015
import FiveS1Direct1015
namespace RectangularH3.Backwards107
theorem official_after_four_first_excess_short_iff_direct_rank_tops1015 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFourFirstExcessShort1015 :=
  official_after_five_first_excess_iff_direct_rank_tops1015.trans
    (scope_rank_top_inputs_after_hit0711 valid_four_first_excess_short1015)
theorem four_first_excess_short_direct_guard_increment1015 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFourFirstExcessShort1015 a b c ↔
      ScopeRankTopGuard0711 scopeAfterFiveFirstExcess1015 a b c ∧ ¬fourFirstExcessShortHit1015 a b c :=
  scope_rank_top_guard_after_hit0711 hs
theorem official_after_four_first_excess_short_iff_direct_boxes1015 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFourFirstExcessShort1015) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterFourFirstExcessShort1015 :=
  official_after_four_first_excess_short_iff_direct_rank_tops1015.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterFourFirstExcessShort1015)
#print axioms official_after_four_first_excess_short_iff_direct_rank_tops1015
#print axioms four_first_excess_short_direct_guard_increment1015
#print axioms official_after_four_first_excess_short_iff_direct_boxes1015
end RectangularH3.Backwards107
