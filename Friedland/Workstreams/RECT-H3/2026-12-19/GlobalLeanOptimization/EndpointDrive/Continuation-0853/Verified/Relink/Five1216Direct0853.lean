import Five1216CutP370853
import Five1014DirectConsumer0812
namespace RectangularH3.Backwards107
theorem official_after_five1216_iff_direct_rank_tops0853 :
    H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFive12160853 :=
  official_after_five1014_iff_direct_rank_tops0812.trans
    (scope_rank_top_inputs_after_hit0711 valid_five1216_0853)
theorem five1216_direct_guard_increment0853 {a b c : ℕ} (hs : Strict a b c) :
    ScopeRankTopGuard0711 scopeAfterFive12160853 a b c ↔
      ScopeRankTopGuard0711 scopeAfterFive10140812 a b c ∧ ¬five1216Hit0853 a b c :=
  scope_rank_top_guard_after_hit0711 hs
theorem official_after_five1216_iff_direct_boxes0853 :
    H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFive12160853) ∧
      DirectFiniteRankBoxInputs0711 scopeAfterFive12160853 :=
  official_after_five1216_iff_direct_rank_tops0853.trans
    (scope_rank_top_iff_direct_boxes0711 scopeAfterFive12160853)
#print axioms official_after_five1216_iff_direct_rank_tops0853
#print axioms five1216_direct_guard_increment0853
#print axioms official_after_five1216_iff_direct_boxes0853
end RectangularH3.Backwards107
