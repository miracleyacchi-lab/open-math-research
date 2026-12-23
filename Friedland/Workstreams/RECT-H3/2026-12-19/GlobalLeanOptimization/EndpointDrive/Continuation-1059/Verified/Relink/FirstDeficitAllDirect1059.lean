import FirstDeficitAllCutP441059
import GeneralS1ShortDirect1015
namespace RectangularH3.Backwards107
theorem official_after_first_deficit_all_iff_direct_rank_tops1059 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFirstDeficitAll1059 :=
  official_after_general_first_excess_short_iff_direct_rank_tops1015.trans
    (scope_rank_top_inputs_after_hit0711 valid_general_first_excess_all1059)
theorem first_deficit_all_direct_guard_increment1059 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFirstDeficitAll1059 a b c ↔
      ScopeRankTopGuard0711 scopeAfterGeneralFirstExcessShort1015 a b c ∧ ¬generalFirstExcessAllHit1059 a b c :=
  scope_rank_top_guard_after_hit0711 hs
theorem official_after_first_deficit_all_iff_direct_boxes1059 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFirstDeficitAll1059) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterFirstDeficitAll1059 :=
  official_after_first_deficit_all_iff_direct_rank_tops1059.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterFirstDeficitAll1059)
#print axioms official_after_first_deficit_all_iff_direct_rank_tops1059
#print axioms first_deficit_all_direct_guard_increment1059
#print axioms official_after_first_deficit_all_iff_direct_boxes1059
end RectangularH3.Backwards107
