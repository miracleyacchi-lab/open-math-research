import GeneralS1CutP421015
import FourS1ShortDirect1015
namespace RectangularH3.Backwards107
theorem official_after_general_first_excess_iff_direct_rank_tops1015 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterGeneralFirstExcess1015 :=
  official_after_four_first_excess_short_iff_direct_rank_tops1015.trans
    (scope_rank_top_inputs_after_hit0711 valid_general_first_excess1015)
theorem general_first_excess_direct_guard_increment1015 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterGeneralFirstExcess1015 a b c ↔
      ScopeRankTopGuard0711 scopeAfterFourFirstExcessShort1015 a b c ∧ ¬generalFirstExcessHit1015 a b c :=
  scope_rank_top_guard_after_hit0711 hs
theorem official_after_general_first_excess_iff_direct_boxes1015 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterGeneralFirstExcess1015) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterGeneralFirstExcess1015 :=
  official_after_general_first_excess_iff_direct_rank_tops1015.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterGeneralFirstExcess1015)
#print axioms official_after_general_first_excess_iff_direct_rank_tops1015
#print axioms general_first_excess_direct_guard_increment1015
#print axioms official_after_general_first_excess_iff_direct_boxes1015
end RectangularH3.Backwards107
